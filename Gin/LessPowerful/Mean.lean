module

public import Gin.Powerful.Sum

/-! # Section 5.3: the mean learns distributions -/

@[expose] public section

namespace Gin

open Finset

universe u

variable {𝒳 : Type u} {ι : Type*}

theorem sumPool_nsmul (f : 𝒳 → ι → ℝ) (k : ℕ) (X : Multiset 𝒳) :
    sumPool f (k • X) = k • sumPool f X := by
  rw [sumPool, Multiset.map_nsmul, Multiset.sum_nsmul]
  rfl

theorem meanPool_apply (f : 𝒳 → ι → ℝ) (X : Multiset 𝒳) (i : ι) :
    meanPool f X i = (X.card : ℝ)⁻¹ * sumPool f X i := rfl

/-- **Section 5.3, copies** (`gin:mean-copies`). Any mean aggregator maps `(S, m)` and `(S, k · m)` to the
same embedding. -/
theorem meanPool_nsmul (f : 𝒳 → ι → ℝ) {k : ℕ} (hk : 1 ≤ k) (X : Multiset 𝒳) :
    meanPool f (k • X) = meanPool f X := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hk)
  ext i
  rw [meanPool_apply, meanPool_apply, sumPool_nsmul, Multiset.card_nsmul, Pi.smul_apply, nsmul_eq_mul]
  push_cast
  rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hk', one_mul]

theorem card_cast_ne_zero {X : Multiset 𝒳} (hX : X ≠ 0) : (X.card : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr fun h => hX (Multiset.card_eq_zero.mp h)

/-- Two multisets have the same distribution exactly when they have a common repetition, of the size
`|X₁| |X₂|`. -/
theorem sameDistribution_iff_nsmul {X₁ X₂ : Multiset 𝒳} (h₁ : X₁ ≠ 0) (h₂ : X₂ ≠ 0) :
    SameDistribution X₁ X₂ ↔ X₂.card • X₁ = X₁.card • X₂ := by
  classical
  rw [Multiset.ext, SameDistribution]
  refine forall_congr' fun x => ?_
  rw [div_eq_div_iff (card_cast_ne_zero h₁) (card_cast_ne_zero h₂), Multiset.count_nsmul,
    Multiset.count_nsmul]
  constructor
  · intro h
    have h' : (X₁.count x * X₂.card : ℕ) = X₂.count x * X₁.card := by
      convert (by exact_mod_cast h : _) using 2
    rw [mul_comm, h', mul_comm]
  · intro h
    have h' : (X₁.count x * X₂.card : ℕ) = X₂.count x * X₁.card := by
      rw [mul_comm, h, mul_comm]
    convert (by exact_mod_cast h' : ((X₁.count x : ℚ) * X₂.card = X₂.count x * X₁.card)) using 2

theorem SameDistribution.ne_zero {X₁ X₂ : Multiset 𝒳} (h : SameDistribution X₁ X₂) (h₂ : X₂ ≠ 0) :
    X₁ ≠ 0 := by
  classical
  rintro rfl
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h₂
  have h1 := h x
  simp only [Multiset.count_zero, Nat.cast_zero, zero_div] at h1
  rcases div_eq_zero_iff.mp h1.symm with h2 | h2
  · exact (Multiset.count_ne_zero.mpr hx) (by exact_mod_cast h2)
  · exact card_cast_ne_zero h₂ h2

theorem SameDistribution.symm {X₁ X₂ : Multiset 𝒳} (h : SameDistribution X₁ X₂) :
    SameDistribution X₂ X₁ := fun x => (h x).symm

/-- **Section 5.3, the mean depends on the distribution** (`gin:mean-distribution`). Any mean aggregator
maps two multisets with the same distribution to the same embedding. -/
theorem meanPool_eq_of_sameDistribution (f : 𝒳 → ι → ℝ) {X₁ X₂ : Multiset 𝒳}
    (h : SameDistribution X₁ X₂) : meanPool f X₁ = meanPool f X₂ := by
  by_cases h₂ : X₂ = 0
  · subst h₂
    by_contra hne
    exact h.symm.ne_zero (fun h₁ => hne (by rw [h₁])) rfl
  have h₁ := h.ne_zero h₂
  rw [← meanPool_nsmul f (Multiset.card_pos.mpr h₂) X₁, (sameDistribution_iff_nsmul h₁ h₂).mp h,
    meanPool_nsmul f (Multiset.card_pos.mpr h₁)]

/-- Equal means are equal sums over the common repetition. -/
theorem sumPool_nsmul_eq_of_meanPool_eq {f : 𝒳 → ι → ℝ} {X₁ X₂ : Multiset 𝒳} (h₁ : X₁ ≠ 0)
    (h₂ : X₂ ≠ 0) (h : meanPool f X₁ = meanPool f X₂) :
    sumPool f (X₂.card • X₁) = sumPool f (X₁.card • X₂) := by
  have hc : ∀ {X : Multiset 𝒳}, X ≠ 0 → (X.card : ℝ) ≠ 0 := fun hX => by
    exact_mod_cast card_cast_ne_zero hX
  ext i
  have hi := congrFun h i
  rw [meanPool_apply, meanPool_apply, inv_mul_eq_iff_eq_mul₀ (hc h₁)] at hi
  rw [sumPool_nsmul, sumPool_nsmul, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul, hi]
  field_simp [hc h₂]

/-- The function `f` of `corollary8`: the logarithm of a prime number for each element. -/
noncomputable def logPrime (Z : 𝒳 → ℕ) (n : ℕ) (x : 𝒳) : Fin n → ℝ :=
  fun _ => Real.log (Nat.nth Nat.Prime (Z x))

/-- The means of the logarithms of distinct primes determine the distribution, for multisets of any
size. -/
theorem sameDistribution_of_meanPool_logPrime {Z : 𝒳 → ℕ} (hZ : Function.Injective Z) {n : ℕ}
    (hn : 0 < n) {X₁ X₂ : Multiset 𝒳} (h₁ : X₁ ≠ 0) (h₂ : X₂ ≠ 0)
    (h : meanPool (logPrime Z n) X₁ = meanPool (logPrime Z n) X₂) : SameDistribution X₁ X₂ := by
  classical
  rw [sameDistribution_iff_nsmul h₁ h₂]
  have h3 := congrFun (sumPool_nsmul_eq_of_meanPool_eq h₁ h₂ h) ⟨0, hn⟩
  simp only [sumPool_apply, logPrime, Multiset.sum_map_eq_toFinsupp_sum] at h3
  exact Multiset.toFinsupp.injective (Finsupp.eq_of_sum_mul_log_prime_eq hZ h3)

/-- **Corollary 8, the paper's function** (`gin:mean-bounded`). For multisets of fewer than `N` elements,
the means of the paper's `f x = N^(-2 Z x)` determine the distribution: the multiplicities in the common
repetition are digits in the base `N²`. -/
theorem corollary8_bounded {Z : 𝒳 → ℕ} (hZ : Function.Injective Z) {n : ℕ} (hn : 0 < n) {N : ℕ}
    {X₁ X₂ : Multiset 𝒳} (h₁ : X₁ ≠ 0) (h₂ : X₂ ≠ 0) (hN₁ : X₁.card < N) (hN₂ : X₂.card < N) :
    meanPool (fun x (_ : Fin n) => ((N : ℝ) ^ (2 * Z x))⁻¹) X₁ =
        meanPool (fun x (_ : Fin n) => ((N : ℝ) ^ (2 * Z x))⁻¹) X₂ ↔ SameDistribution X₁ X₂ := by
  refine ⟨fun h => ?_, meanPool_eq_of_sameDistribution _⟩
  have hf : (fun x (_ : Fin n) => ((N : ℝ) ^ (2 * Z x))⁻¹) = code Z (N ^ 2) n := by
    funext x i
    rw [code, Nat.cast_pow, pow_mul]
  rw [hf] at h
  rw [sameDistribution_iff_nsmul h₁ h₂]
  have hc : ∀ {a b : ℕ}, a < N → b < N → a * b < N ^ 2 := fun ha hb => by
    rw [sq]
    exact Nat.mul_lt_mul'' ha hb
  refine sumPool_code_injOn hZ (N ^ 2) hn ?_ ?_ (sumPool_nsmul_eq_of_meanPool_eq h₁ h₂ h)
  · exact (Multiset.card_nsmul _ _).trans_lt (hc hN₂ hN₁)
  · exact (Multiset.card_nsmul _ _).trans_lt (hc hN₁ hN₂)

/-- Two multisets with the same distribution, with `|X₁| ≤ |X₂|`: the multiplicities in `X₂` are those in
`X₁` times a rational number `q ≥ 1`. -/
theorem sameDistribution_iff_exists_rat {X₁ X₂ : Multiset 𝒳} (h₁ : X₁ ≠ 0)
    (hc : X₁.card ≤ X₂.card) : SameDistribution X₁ X₂ ↔
      ∃ q : ℚ, 1 ≤ q ∧ open Classical in ∀ x, (X₂.count x : ℚ) = q * X₁.count x := by
  classical
  have h₂ : X₂ ≠ 0 := fun h => h₁ (Multiset.card_eq_zero.mp (by rw [h] at hc; simpa using hc))
  have hp₁ := card_cast_ne_zero h₁
  have hp₂ := card_cast_ne_zero h₂
  constructor
  · intro h
    refine ⟨X₂.card / X₁.card, ?_, fun x => ?_⟩
    · rw [le_div_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) hp₁.symm), one_mul]
      exact_mod_cast hc
    · have := h x
      field_simp at this ⊢
      linarith
  · rintro ⟨q, hq, h⟩
    -- The sizes have the same ratio.
    have hq' : (X₂.card : ℚ) = q * X₁.card := by
      have hs : X₁.toFinset ∪ X₂.toFinset = X₂.toFinset ∪ X₁.toFinset := union_comm _ _
      have hcard : ∀ (X Y : Multiset 𝒳), (X.card : ℚ) = ∑ x ∈ X.toFinset ∪ Y.toFinset, (X.count x : ℚ) :=
        fun X Y => by
          rw [← Multiset.toFinset_sum_count_eq X]
          push_cast
          refine sum_subset subset_union_left fun x _ hx => ?_
          rw [Multiset.count_eq_zero.mpr fun h => hx (Multiset.mem_toFinset.mpr h), Nat.cast_zero]
      rw [hcard X₁ X₂, hcard X₂ X₁, hs, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      convert h x
    intro x
    have hq0 : q ≠ 0 := by linarith
    rw [hq', show (X₂.count x : ℚ) = q * X₁.count x by convert h x, mul_div_mul_left _ _ hq0]

/-- **Corollary 8** (`theorem:mean`), corrected. On a countable `𝒳` there is `f` such that the means of
`f` over two nonempty multisets are equal if and only if the multisets have the same distribution. That
is, for `|X₁| ≤ |X₂|`, the multiplicities in `X₂` are those in `X₁` times a rational number `q ≥ 1`. The
paper says an integer (`corollary8_integer`), in the statement and in the reduction "without loss of
generality" that starts its proof. The dimension `n` is positive.

Departure from the paper: its function `f x = N^(-2 Z x)` needs a bound `N` on the sizes, which the
statement does not have, and the paper gives no argument for it (`corollary8_bounded` is the claim with the
bound). The logarithms of distinct primes need none. In the place of the reduction, both proofs compare the
sums over a common repetition of the two multisets, `|X₂|` copies of `X₁` and `|X₁|` copies of `X₂`. -/
theorem corollary8 [Countable 𝒳] {n : ℕ} (hn : 0 < n) :
    (∃ f : 𝒳 → Fin n → ℝ, ∀ X₁ X₂ : Multiset 𝒳, X₁ ≠ 0 → X₂ ≠ 0 →
      (meanPool f X₁ = meanPool f X₂ ↔ SameDistribution X₁ X₂)) ∧
    ∀ X₁ X₂ : Multiset 𝒳, X₁ ≠ 0 → X₁.card ≤ X₂.card → (SameDistribution X₁ X₂ ↔
      ∃ q : ℚ, 1 ≤ q ∧ open Classical in ∀ x, (X₂.count x : ℚ) = q * X₁.count x) := by
  obtain ⟨Z, hZ⟩ := exists_injective_nat 𝒳
  exact ⟨⟨logPrime Z n, fun X₁ X₂ h₁ h₂ => ⟨sameDistribution_of_meanPool_logPrime hZ hn h₁ h₂,
    meanPool_eq_of_sameDistribution _⟩⟩, fun X₁ X₂ h₁ hc => sameDistribution_iff_exists_rat h₁ hc⟩

/-- **Corollary 8, the integer** (`gin:mean-integer`). Two multisets can have the same distribution when
neither is a repetition of the other: `{0, 0, 1, 1}` and `{0, 0, 0, 1, 1, 1}`. -/
theorem corollary8_integer : ∃ X₁ X₂ : Multiset (Fin 2), X₁ ≠ 0 ∧ X₁.card ≤ X₂.card ∧
    SameDistribution X₁ X₂ ∧ ¬ ∃ k : ℕ, X₂ = k • X₁ := by
  refine ⟨{0, 0, 1, 1}, {0, 0, 0, 1, 1, 1}, by decide, by decide,
    (sameDistribution_iff_nsmul (by decide) (by decide)).mpr (by decide), ?_⟩
  rintro ⟨k, hk⟩
  have := congrArg Multiset.card hk
  rw [Multiset.card_nsmul] at this
  have h6 : 6 = k * 4 := this
  omega

/-- **Corollary 8, when the paper's form holds** (`gin:mean-integer-iff`). For two nonempty multisets with
the same distribution, `X₂` is a repetition of `X₁` exactly when `|X₁|` divides `|X₂|`. -/
theorem SameDistribution.exists_nsmul_iff {X₁ X₂ : Multiset 𝒳} (h₁ : X₁ ≠ 0)
    (h : SameDistribution X₁ X₂) : (∃ k : ℕ, X₂ = k • X₁) ↔ X₁.card ∣ X₂.card := by
  classical
  constructor
  · rintro ⟨k, rfl⟩
    rw [Multiset.card_nsmul]
    exact Dvd.intro_left k rfl
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h₂ : X₂ ≠ 0 := h.symm.ne_zero h₁
    have h3 := (sameDistribution_iff_nsmul h₁ h₂).mp h
    have hpos : 0 < X₁.card := Multiset.card_pos.mpr h₁
    ext x
    have h4 := congrArg (Multiset.count x) h3
    rw [Multiset.count_nsmul, Multiset.count_nsmul, hk, mul_assoc] at h4
    rw [Multiset.count_nsmul]
    exact (Nat.eq_of_mul_eq_mul_left hpos h4).symm

/-- **Sections 4.1 and 5.3, the mean on sets** (`gin:mean-set`). On a countable `𝒳` there is `f` such that
the mean of `f` is different for each nonempty finite set, though not for each multiset. When the features
of the neighbors never repeat, the mean aggregator is as powerful as the sum: every function of the
multiset, such as any sum, is a function of the mean. -/
theorem meanPool_injOn_nodup [Countable 𝒳] {n : ℕ} (hn : 0 < n) :
    ∃ f : 𝒳 → Fin n → ℝ, Set.InjOn (meanPool f) {X | X ≠ 0 ∧ X.Nodup} ∧
      ∀ {β : Type*} [Nonempty β] (g : Multiset 𝒳 → β), ∃ φ : (Fin n → ℝ) → β,
        ∀ X, X ≠ 0 → X.Nodup → g X = φ (meanPool f X) := by
  classical
  obtain ⟨⟨f, hf⟩, -⟩ := corollary8 (𝒳 := 𝒳) hn
  have h : Set.InjOn (meanPool f) {X | X ≠ 0 ∧ X.Nodup} := by
    rintro X ⟨hX, hXn⟩ Y ⟨hY, hYn⟩ h
    have h1 := (sameDistribution_iff_nsmul hX hY).mp ((hf X Y hX hY).mp h)
    refine (Multiset.Nodup.ext hXn hYn).mpr fun x => ?_
    rw [← Multiset.mem_nsmul_of_ne_zero (Multiset.card_pos.mpr hY).ne', h1,
      Multiset.mem_nsmul_of_ne_zero (Multiset.card_pos.mpr hX).ne']
  exact ⟨f, h, fun g => (h.exists_factor g).imp fun φ hφ X hX hXn => hφ X ⟨hX, hXn⟩⟩

/-- **Section 4.1, the mean on multisets** (`gin:mean-multiset`). No mean aggregator is injective on
multisets. -/
theorem meanPool_not_injective (f : 𝒳 → ι → ℝ) (x : 𝒳) :
    ¬ Set.InjOn (meanPool f) {X | X ≠ 0} := fun h => by
  have := congrArg Multiset.card (h (show 2 • {x} ∈ _ by simp) (show ({x} : Multiset 𝒳) ∈ _ by simp)
    (meanPool_nsmul f (by omega) {x}))
  simp at this

end Gin
