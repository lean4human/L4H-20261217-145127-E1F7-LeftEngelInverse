import LocallySolvableNormal
import Lean.Elab.Tactic.Omega

namespace LeftEngelInverse

private theorem shift_repeat {G : Type*} [Group G] {x a : G} {i j : ℕ}
    (same : engelWord x a i = engelWord x a j) (k : ℕ) :
    engelWord x a (i + k) = engelWord x a (j + k) := by
  induction k with
  | zero => simpa using same
  | succ k ih =>
      rw [Nat.add_succ, Nat.add_succ, engelWord, engelWord, ih]

/-- Repetition can occur in a terminating orbit only at or beyond the stopping point. -/
theorem repeated_term_eq_one_of_termination {G : Type*} [Group G] {x a : G} {i j : ℕ}
    (earlier : i < j) (same : engelWord x a i = engelWord x a j)
    (terminates : ∃ m, engelWord x a m = 1) :
    engelWord x a i = 1 := by
  classical
  have sticky (k : ℕ) : engelWord x a (Nat.find terminates + k) = 1 := by
    induction k with
    | zero => simpa using Nat.find_spec terminates
    | succ k ih =>
        rw [Nat.add_succ, engelWord, ih]
        simp
  by_cases late : Nat.find terminates ≤ j
  · have stopped : engelWord x a j = 1 := by
      simpa only [Nat.add_sub_of_le late] using sticky (j - Nat.find terminates)
    exact same.trans stopped
  · have finish := shift_repeat same (Nat.find terminates - j)
    rw [Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_of_not_ge late)), Nat.find_spec terminates] at finish
    have attempted : Nat.find terminates ≤ i + (Nat.find terminates - j) :=
      Nat.find_min' terminates finish
    omega

private theorem map_iterate {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (x a : G) (n : ℕ) : f (engelWord x a n) = engelWord (f x) (f a) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [engelWord, ih]

theorem repeating_nontrivial_term_undetected_by_solvable_quotients
    {G Q : Type*} [Group G] [Group Q] [Group.IsSolvable Q]
    (q : G →* Q) (onto : Function.Surjective q) {a x : G}
    (engel : leftEngelElement a) {i j : ℕ} (earlier : i < j)
    (same : engelWord x a⁻¹ i = engelWord x a⁻¹ j) :
    q (engelWord x a⁻¹ i) = 1 := by
  have invEngel : leftEngelElement (q a⁻¹) := by
    rw [map_inv]
    exact (solvable_leftEngel_inverse (q a)).mpr (leftEngel_surjective q onto engel)
  have mapped := congrArg q same
  rw [map_iterate, map_iterate] at mapped
  rw [map_iterate]
  exact repeated_term_eq_one_of_termination earlier mapped (invEngel (q x))

theorem reverse_orbit_injective_of_residually_solvable
    {G : Type*} [Group G] {a x : G}
    (separate : ∀ y : G, y ≠ 1 → ∃ (Q : Type) (_ : Group Q) (_ : Group.IsSolvable Q)
      (q : G →* Q), Function.Surjective q ∧ q y ≠ 1)
    (engel : leftEngelElement a) (nonterminating : ∀ n, engelWord x a⁻¹ n ≠ 1) :
    Function.Injective (engelWord x a⁻¹) := by
  suffices noRepeat : ∀ i j : ℕ, i < j → engelWord x a⁻¹ i ≠ engelWord x a⁻¹ j by
    intro i j same
    rcases lt_trichotomy i j with before | equal | after
    · exact (noRepeat i j before same).elim
    · exact equal
    · exact (noRepeat j i after same.symm).elim
  intro i j earlier same
  obtain ⟨Q, _, _, q, onto, detects⟩ := separate _ (nonterminating i)
  exact detects (repeating_nontrivial_term_undetected_by_solvable_quotients q onto engel earlier same)


private theorem word_add_index {G : Type*} [Group G] (x a : G) (i n : ℕ) :
    engelWord x a (i + n) = engelWord (engelWord x a i) a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, engelWord, engelWord, ih]

/-- The inverse orbit of a witness stays injective after quotienting out a
locally solvable normal subgroup, when the quotient is residually solvable. -/
theorem reverse_orbit_injective_in_residually_solvable_quotient
    {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (localSolvable : ∀ P : Subgroup G, P ≤ N → P.FG → Group.IsSolvable P)
    (separate : ∀ y : G ⧸ N, y ≠ 1 →
      ∃ (Q : Type) (_ : Group Q) (_ : Group.IsSolvable Q)
        (f : (G ⧸ N) →* Q), Function.Surjective f ∧ f y ≠ 1)
    {a x : G} (engel : leftEngelElement a)
    (nonterminating : ∀ n, engelWord x a⁻¹ n ≠ 1) :
    Function.Injective
      (fun n => (QuotientGroup.mk' N) (engelWord x a⁻¹ n)) := by
  let q := QuotientGroup.mk' N
  have quotientEngel := leftEngel_surjective q (QuotientGroup.mk'_surjective N) engel
  have quotientNonterminating : ∀ n, engelWord (q x) (q a)⁻¹ n ≠ 1 := by
    intro n stops
    have inN : engelWord x a⁻¹ n ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (engelWord x a⁻¹ n) = 1
      rwa [map_iterate, map_inv]
    obtain ⟨j, hj⟩ := inverse_iteration_in_locally_solvable_normal N localSolvable engel inN
    apply nonterminating (n + j)
    exact (word_add_index x a⁻¹ n j).trans hj
  have injective := reverse_orbit_injective_of_residually_solvable
    separate quotientEngel quotientNonterminating
  intro i j same
  apply injective
  change q (engelWord x a⁻¹ i) = q (engelWord x a⁻¹ j) at same
  simpa only [map_iterate, map_inv] using same

end LeftEngelInverse

#print axioms LeftEngelInverse.reverse_orbit_injective_of_residually_solvable
#print axioms LeftEngelInverse.reverse_orbit_injective_in_residually_solvable_quotient
