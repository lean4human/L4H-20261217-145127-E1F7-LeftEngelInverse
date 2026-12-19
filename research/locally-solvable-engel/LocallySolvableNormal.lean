import Solvable
import Mathlib.GroupTheory.Finiteness
import Mathlib.Data.Nat.Init
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

namespace LeftEngelInverse

private theorem word_map' {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (x a : G) (n : ℕ) : f (engelWord x a n) = engelWord (f x) (f a) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [engelWord, map_mul, map_inv, ih]

private theorem word_add' {G : Type*} [Group G] (x a : G) (m n : ℕ) :
    engelWord x a (m + n) = engelWord (engelWord x a m) a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc]
    change (engelWord x a (m+n))⁻¹ * a⁻¹ * engelWord x a (m+n) * a = _
    rw [ih]
    rfl

theorem finite_engel_orbit_subgroup {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {a x : G} (hx : x ∈ N) {n : ℕ} (stop : engelWord x a n = 1) :
    ∃ P : Subgroup G, P.FG ∧ P ≤ N ∧ x ∈ P ∧ a ∈ Subgroup.normalizer (P : Set G) := by
  let word := engelWord x a
  let S : Set G := Set.range (fun i : Fin (n+1) => word i.val)
  let P := Subgroup.closure S
  have wN (i : ℕ) : word i ∈ N := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      change (word i)⁻¹ * a⁻¹ * word i * a ∈ N
      rw [show (word i)⁻¹ * a⁻¹ * word i * a = (word i)⁻¹ * (a⁻¹ * word i * (a⁻¹)⁻¹) by group]
      exact N.mul_mem (N.inv_mem ih) (Subgroup.Normal.conj_mem inferInstance _ ih _)
  have wP (i : ℕ) (hi : i ≤ n) : word i ∈ P :=
    Subgroup.subset_closure ⟨⟨i, by omega⟩, rfl⟩
  refine ⟨P, (Subgroup.fg_iff P).mpr ⟨S, rfl, Set.finite_range _⟩, ?_, wP 0 (by omega), ?_⟩
  · change Subgroup.closure S ≤ N
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact wN i.val
  · have forward (i : ℕ) (hi : i ≤ n) : a⁻¹ * word i * a ∈ P := by
      by_cases eq : i = n
      · subst i
        simp [word, stop]
      · have relation : a⁻¹ * word i * a = word i * word (i+1) := by
          dsimp [word]
          rw [engelWord]
          group
        rw [relation]
        exact P.mul_mem (wP i hi) (wP (i+1) (by omega))
    have backward (i : ℕ) (hi : i ≤ n) : a * word i * a⁻¹ ∈ P := by
      refine Nat.decreasingInduction (motive := fun j _ => a * word j * a⁻¹ ∈ P) ?_ ?_ hi
      · intro i hi ih
        have relation : a * word i * a⁻¹ = word i * (a * word (i+1) * a⁻¹)⁻¹ := by
          dsimp [word]
          rw [engelWord]
          group
        rw [relation]
        exact P.mul_mem (wP i (by omega)) (P.inv_mem ih)
      · simp [word, stop]
    have preserves (b : G) (onGenerators : ∀ i : Fin (n+1), b * word i.val * b⁻¹ ∈ P) :
        ∀ z ∈ P, b * z * b⁻¹ ∈ P := by
      intro z hz
      apply Subgroup.closure_induction (k := S) (p := fun z _ => b * z * b⁻¹ ∈ P) _ _ _ _ hz
      · rintro _ ⟨i, rfl⟩
        exact onGenerators i
      · simp
      · intro u v _ _ hu hv
        rw [show b * (u*v) * b⁻¹ = (b*u*b⁻¹) * (b*v*b⁻¹) by group]
        exact P.mul_mem hu hv
      · intro u _ hu
        rw [show b * u⁻¹ * b⁻¹ = (b*u*b⁻¹)⁻¹ by group]
        exact P.inv_mem hu
    have stable := preserves a (fun i => backward i.val (by omega))
    have stableInv := preserves a⁻¹ (fun i => by simpa using forward i.val (by omega))
    apply Subgroup.mem_normalizer_iff.mpr
    intro z
    exact ⟨stable z, fun h => by simpa [mul_assoc] using stableInv (a*z*a⁻¹) h⟩

#print axioms finite_engel_orbit_subgroup

theorem inverse_iteration_in_locally_solvable_normal
    {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (localSolvable : ∀ P : Subgroup G, P ≤ N → P.FG → Group.IsSolvable P)
    {a x : G} (engel : leftEngelElement a) (hx : x ∈ N) :
    ∃ n : ℕ, engelWord x a⁻¹ n = 1 := by
  obtain ⟨n, hn⟩ := engel x
  obtain ⟨P, fg, contained, xP, aNorm⟩ := finite_engel_orbit_subgroup N hx hn
  let J := P ⊔ Subgroup.zpowers a
  have pJ : P ≤ J := le_sup_left
  have aJ : a ∈ J := (show Subgroup.zpowers a ≤ J from le_sup_right) (Subgroup.mem_zpowers a)
  let α : J := ⟨a, aJ⟩
  let χ : J := ⟨x, pJ xP⟩
  let R := P.subgroupOf J
  have normalJ : J ≤ Subgroup.normalizer (P : Set G) :=
    sup_le Subgroup.le_normalizer (Subgroup.zpowers_le.mpr aNorm)
  have : R.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer pJ).mpr normalJ
  have : Group.IsSolvable P := localSolvable P contained fg
  have : Group.IsSolvable R := Group.isSolvable_of_isSolvable_injective
    (f := (Subgroup.subgroupOfEquivOfLe pJ).toMonoidHom)
    (Subgroup.subgroupOfEquivOfLe pJ).injective
  let q := QuotientGroup.mk' R
  let Z := Subgroup.zpowers α
  have top : R ⊔ Z = ⊤ := by
    apply Subgroup.map_subtype_inj.mp
    rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le pJ, MonoidHom.map_zpowers,
      Subgroup.map_top, Subgroup.range_subtype]
    rfl
  have topImage : Z.map q = ⊤ := by
    have h := congrArg (Subgroup.map q) top
    rw [Subgroup.map_sup, Subgroup.map_top, q.range_eq_top_of_surjective
      (QuotientGroup.mk'_surjective R)] at h
    have zR : R.map q = ⊥ := (Subgroup.map_eq_bot_iff _).mpr
      (by rw [QuotientGroup.ker_mk'])
    simpa [zR] using h
  have : IsCyclic (J ⧸ R) := by
    apply isCyclic_of_surjective (q.comp Z.subtype)
    apply MonoidHom.range_eq_top.mp
    rw [MonoidHom.range_comp, Subgroup.range_subtype, topImage]
  have : Group.IsSolvable J := Group.isSolvable_of_subgroup_quotient R
  have engelJ : leftEngelElement α := by
    intro y
    obtain ⟨j, hj⟩ := engel y.val
    refine ⟨j, Subtype.ext ?_⟩
    exact (word_map' J.subtype y α j).trans hj
  obtain ⟨j, hj⟩ := (solvable_leftEngel_inverse α).mpr engelJ χ
  exact ⟨j, (word_map' J.subtype χ α⁻¹ j).symm.trans (congrArg J.subtype hj)⟩

theorem leftEngel_inverse_of_locally_solvable_normal_extension
    {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (localSolvable : ∀ P : Subgroup G, P ≤ N → P.FG → Group.IsSolvable P)
    (a : G) (engel : leftEngelElement a)
    (quotientEngel : leftEngelElement ((QuotientGroup.mk' N) a⁻¹)) :
    leftEngelElement a⁻¹ := by
  intro x
  let q := QuotientGroup.mk' N
  obtain ⟨n, hn⟩ := quotientEngel (q x)
  have inN : engelWord x a⁻¹ n ∈ N :=
    (QuotientGroup.eq_one_iff _).mp ((word_map' q x a⁻¹ n).trans hn)
  obtain ⟨j, hj⟩ := inverse_iteration_in_locally_solvable_normal N localSolvable engel inN
  exact ⟨n+j, (word_add' x a⁻¹ n j).trans hj⟩

#print axioms leftEngel_inverse_of_locally_solvable_normal_extension

theorem leftEngel_inverse_of_locally_solvable_kernel_solvable_quotient
    {G : Type*} [Group G] (N : Subgroup G) [N.Normal] [Group.IsSolvable (G ⧸ N)]
    (localSolvable : ∀ P : Subgroup G, P ≤ N → P.FG → Group.IsSolvable P)
    (a : G) (engel : leftEngelElement a) : leftEngelElement a⁻¹ := by
  let q := QuotientGroup.mk' N
  apply leftEngel_inverse_of_locally_solvable_normal_extension N localSolvable a engel
  rw [map_inv]
  exact (solvable_leftEngel_inverse (q a)).mpr
    (leftEngel_surjective q (QuotientGroup.mk'_surjective N) engel)

#print axioms leftEngel_inverse_of_locally_solvable_kernel_solvable_quotient

end LeftEngelInverse
