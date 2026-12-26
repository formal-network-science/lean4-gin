module

public import Gin.LessPowerful.Mean

/-! # Section 5.4: max-pooling learns sets -/

@[expose] public section

namespace Gin

universe u

variable {𝒳 : Type u} {ι : Type*}

/-- **Section 5.4, max-pooling depends on the underlying set** (`gin:max-set`). Any max aggregator maps two
multisets with the same underlying set to the same embedding. -/
theorem maxPool_eq_of_mem_iff (f : 𝒳 → ι → ℝ) {X₁ X₂ : Multiset 𝒳} (h : ∀ x, x ∈ X₁ ↔ x ∈ X₂) :
    maxPool f X₁ = maxPool f X₂ := by
  funext i
  simp only [maxPool, h]

/-- The elementwise maximum of a nonempty multiset is a maximum. -/
theorem isGreatest_maxPool (f : 𝒳 → ι → ℝ) {X : Multiset 𝒳} (hX : X ≠ 0) (i : ι) :
    IsGreatest {r | ∃ x ∈ X, f x i = r} (maxPool f X i) := by
  have hfin : {r | ∃ x ∈ X, f x i = r}.Finite := by
    classical
    refine (X.toFinset.finite_toSet.image fun x => f x i).subset ?_
    rintro r ⟨x, hx, rfl⟩
    exact ⟨x, by simpa using hx, rfl⟩
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hX
  have hne : {r | ∃ x ∈ X, f x i = r}.Nonempty := ⟨_, x, hx, rfl⟩
  exact ⟨hne.csSup_mem hfin, fun r hr => le_csSup hfin.bddAbove hr⟩

/-- **Corollary 9** (`theorem:max-pooling`). On a countable `𝒳` there is `f`, with values in the sequences
of real numbers, such that the elementwise maxima of `f` over two nonempty multisets are equal if and only
if the multisets have the same underlying set. It is the paper's: `f x` has the coordinate `1` at `Z x`
and `0` elsewhere. -/
theorem corollary9 [Countable 𝒳] : ∃ f : 𝒳 → ℕ → ℝ, ∀ X₁ X₂ : Multiset 𝒳, X₁ ≠ 0 → X₂ ≠ 0 →
    (maxPool f X₁ = maxPool f X₂ ↔ ∀ x, x ∈ X₁ ↔ x ∈ X₂) := by
  obtain ⟨Z, hZ⟩ := exists_injective_nat 𝒳
  let f : 𝒳 → ℕ → ℝ := fun x i => if i = Z x then 1 else 0
  -- The maximum is `1` at the coordinates of the elements, and `0` at the others.
  have key : ∀ X : Multiset 𝒳, X ≠ 0 → ∀ x, maxPool f X (Z x) = 1 ↔ x ∈ X := by
    intro X hX x
    obtain ⟨⟨y, hy, hyx⟩, hub⟩ := isGreatest_maxPool f hX (Z x)
    constructor
    · intro h
      rw [h] at hyx
      by_cases hxy : Z x = Z y
      · rwa [hZ hxy]
      · simp only [f, hxy, ite_false] at hyx
        exact absurd hyx zero_ne_one
    · intro hx
      refine le_antisymm ?_ (hub ⟨x, hx, by simp [f]⟩)
      rw [← hyx]
      simp only [f]
      split_ifs <;> norm_num
  exact ⟨f, fun X₁ X₂ h₁ h₂ => ⟨fun h x => by rw [← key X₁ h₁ x, ← key X₂ h₂ x, h],
    maxPool_eq_of_mem_iff f⟩⟩

/-- **Section 5.4, neither the structure nor the distribution** (`gin:max-neither`). Max-pooling maps to
the same embedding two multisets with different distributions, whatever `f`: `{x, y}` and `{x, y, y}`. -/
theorem maxPool_neither (f : 𝒳 → ι → ℝ) {x y : 𝒳} (hxy : x ≠ y) :
    maxPool f {x, y} = maxPool f {x, y, y} ∧ ¬ SameDistribution {x, y} {x, y, y} := by
  classical
  refine ⟨maxPool_eq_of_mem_iff f fun z => by simp, fun h => ?_⟩
  have h1 := congrArg (Multiset.count x) ((sameDistribution_iff_nsmul (by simp) (by simp)).mp h)
  simp only [Multiset.count_nsmul, Multiset.insert_eq_cons, Multiset.card_cons,
    Multiset.card_singleton, Multiset.count_cons_self, Multiset.count_cons_of_ne hxy,
    Multiset.count_singleton, ite_eq_right hxy] at h1
  omega

/-- **Figure 2, what the aggregators capture** (`fig:ranking`). Over all functions `f`, the sum captures
exactly the multiset, the mean exactly its distribution, and the maximum exactly its underlying set. -/
theorem aggregators_capture {X₁ X₂ : Multiset 𝒳} (h₁ : X₁ ≠ 0) (h₂ : X₂ ≠ 0) :
    ((∀ f : 𝒳 → Fin 1 → ℝ, sumPool f X₁ = sumPool f X₂) ↔ X₁ = X₂) ∧
    ((∀ f : 𝒳 → Fin 1 → ℝ, meanPool f X₁ = meanPool f X₂) ↔ SameDistribution X₁ X₂) ∧
    ((∀ f : 𝒳 → Fin 1 → ℝ, maxPool f X₁ = maxPool f X₂) ↔ ∀ x, x ∈ X₁ ↔ x ∈ X₂) := by
  classical
  -- The function `1` at `x` and `0` elsewhere counts the copies of `x`.
  let δ : 𝒳 → 𝒳 → Fin 1 → ℝ := fun x y _ => if x = y then 1 else 0
  have hδ : ∀ x (X : Multiset 𝒳), sumPool (δ x) X 0 = X.count x := fun x X => by
    rw [sumPool_apply, Multiset.count, Multiset.countP_eq_card_filter]
    induction X using Multiset.induction_on with
    | empty => simp
    | cons y X ih =>
      by_cases hxy : x = y <;> simp_all [δ, add_comm]
  refine ⟨⟨fun h => ?_, fun h f => by rw [h]⟩, ⟨fun h => ?_, fun h f =>
    meanPool_eq_of_sameDistribution f h⟩, ⟨fun h x => ?_, fun h f => maxPool_eq_of_mem_iff f h⟩⟩
  · ext x
    exact_mod_cast (hδ x X₁).symm.trans ((congrFun (h (δ x)) 0).trans (hδ x X₂))
  · rw [sameDistribution_iff_nsmul h₁ h₂]
    ext x
    exact_mod_cast (hδ x _).symm.trans ((congrFun (sumPool_nsmul_eq_of_meanPool_eq h₁ h₂ (h (δ x)))
      0).trans (hδ x _))
  · have key : ∀ X : Multiset 𝒳, X ≠ 0 → (maxPool (δ x) X 0 = 1 ↔ x ∈ X) := fun X hX => by
      obtain ⟨⟨y, hy, hyx⟩, hub⟩ := isGreatest_maxPool (δ x) hX 0
      constructor
      · intro h
        rw [h] at hyx
        by_cases hxy : x = y
        · rwa [hxy]
        · simp only [δ, hxy, ite_false] at hyx
          exact absurd hyx zero_ne_one
      · intro hx
        refine le_antisymm ?_ (hub ⟨x, hx, by simp [δ]⟩)
        rw [← hyx]
        simp only [δ]
        split_ifs <;> norm_num
    rw [← key X₁ h₁, ← key X₂ h₂, h (δ x)]

/-- **Figure 2, the ranking** (`gin:ranking`). The sum is more powerful than the mean, and the mean than
the maximum: what one of them distinguishes, for some `f`, the one before it distinguishes, for some `f`.
The ranking is strict (`aggregators_ranking_strict`). -/
theorem aggregators_ranking {X₁ X₂ : Multiset 𝒳} (h₁ : X₁ ≠ 0) (h₂ : X₂ ≠ 0) :
    ((∀ f : 𝒳 → Fin 1 → ℝ, sumPool f X₁ = sumPool f X₂) → ∀ f : 𝒳 → Fin 1 → ℝ,
      meanPool f X₁ = meanPool f X₂) ∧
    ((∀ f : 𝒳 → Fin 1 → ℝ, meanPool f X₁ = meanPool f X₂) → ∀ f : 𝒳 → Fin 1 → ℝ,
      maxPool f X₁ = maxPool f X₂) := by
  classical
  obtain ⟨hs, hm, hx⟩ := aggregators_capture h₁ h₂
  refine ⟨fun h f => by rw [hs.mp h], fun h => hx.mpr fun x => ?_⟩
  have h1 := (sameDistribution_iff_nsmul h₁ h₂).mp (hm.mp h)
  rw [← Multiset.mem_nsmul_of_ne_zero (Multiset.card_pos.mpr h₂).ne', h1,
    Multiset.mem_nsmul_of_ne_zero (Multiset.card_pos.mpr h₁).ne']

/-- **Figure 2, the ranking is strict** (`gin:ranking-strict`). The converses fail: the mean does not
separate a multiset from its double, and the maximum does not separate `{x, y}` from `{x, y, y}`. -/
theorem aggregators_ranking_strict {x y : 𝒳} (hxy : x ≠ y) :
    ((∀ f : 𝒳 → Fin 1 → ℝ, meanPool f {x} = meanPool f (2 • {x})) ∧
      ¬ ∀ f : 𝒳 → Fin 1 → ℝ, sumPool f {x} = sumPool f (2 • {x})) ∧
    (∀ f : 𝒳 → Fin 1 → ℝ, maxPool f {x, y} = maxPool f {x, y, y}) ∧
      ¬ ∀ f : 𝒳 → Fin 1 → ℝ, meanPool f {x, y} = meanPool f {x, y, y} := by
  refine ⟨⟨fun f => (meanPool_nsmul f (by omega) {x}).symm, fun h => ?_⟩,
    fun f => (maxPool_neither f hxy).1, fun h => ?_⟩
  · have := congrArg Multiset.card ((aggregators_capture (by simp) (by simp)).1.mp h)
    simp at this
  · exact (maxPool_neither (fun _ => (0 : Fin 1 → ℝ)) hxy).2
      ((aggregators_capture (by simp) (by simp)).2.1.mp h)

end Gin
