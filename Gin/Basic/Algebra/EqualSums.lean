module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Basic.Real.Basic

/-! # Lists of natural numbers with equal sums of every polynomial of small degree

The construction of Prouhet, for the problem of Prouhet, Tarry and Escott. -/

@[expose] public section

namespace Polynomial

/-- The difference `p(x) - p(x + 1)` has a smaller degree than `p`. -/
theorem degree_sub_taylor_one_lt {n : ℕ} {p : ℝ[X]} (hp : p.degree < (n + 1 : ℕ)) :
    (p - taylor 1 p).degree < n := by
  rcases eq_or_ne p 0 with rfl | h0
  · simp
  · refine (degree_sub_lt_left (degree_taylor p 1).symm h0 (leadingCoeff_taylor 1 p).symm).trans_le ?_
    rw [degree_eq_natDegree h0] at hp ⊢
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hp)

/-- There are two different lists of natural numbers, all at least `M`, over which every polynomial of
degree less than `n` has the same sum. The number `M` is in the first list only. -/
theorem exists_lists_sum_eval_eq (M n : ℕ) : ∃ l₁ l₂ : List ℕ, (∀ x ∈ l₁, M ≤ x) ∧ (∀ x ∈ l₂, M < x) ∧
    M ∈ l₁ ∧ ∀ p : ℝ[X], p.degree < n →
      (l₁.map fun x : ℕ => p.eval (x : ℝ)).sum = (l₂.map fun x : ℕ => p.eval (x : ℝ)).sum := by
  induction n with
  | zero =>
    refine ⟨[M], [], by simp, by simp, by simp, fun p hp => ?_⟩
    have : p = 0 := degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp (by simpa using hp))
    simp [this]
  | succ n ih =>
    obtain ⟨l₁, l₂, h₁, h₂, hM, h⟩ := ih
    refine ⟨l₁ ++ l₂.map (· + 1), l₂ ++ l₁.map (· + 1), fun x hx => ?_, fun x hx => ?_,
      List.mem_append_left _ hM, fun p hp => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact h₁ x hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact (h₂ y hy).le.trans (Nat.le_succ y)
    · rcases List.mem_append.mp hx with hx | hx
      · exact h₂ x hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact Nat.lt_succ_of_le (h₁ y hy)
    · have h3 := h _ (degree_sub_taylor_one_lt hp)
      have h4 : ∀ l : List ℕ, (l.map fun x : ℕ => (p - taylor 1 p).eval (x : ℝ)).sum =
          (l.map fun x : ℕ => p.eval (x : ℝ)).sum - ((l.map (· + 1)).map fun x : ℕ => p.eval (x : ℝ)).sum :=
        fun l => by
          rw [List.map_map]
          induction l with
          | nil => simp
          | cons x l ihl =>
            rw [List.map_cons, List.sum_cons, ihl, List.map_cons, List.sum_cons, List.map_cons,
              List.sum_cons, eval_sub, taylor_eval, Function.comp_apply, Nat.cast_add, Nat.cast_one]
            ring
      rw [h4, h4] at h3
      rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
      linarith

/-- A real polynomial has a constant sign on the large natural numbers. -/
theorem eventually_nonneg_or_nonpos (p : ℝ[X]) : (∀ᶠ s : ℕ in Filter.atTop, 0 ≤ p.eval (s : ℝ)) ∨
    ∀ᶠ s : ℕ in Filter.atTop, p.eval (s : ℝ) ≤ 0 := by
  rcases le_or_gt p.degree 0 with h | h
  · rw [eq_C_of_degree_le_zero h]
    simp only [eval_C]
    exact (le_total 0 (p.coeff 0)).imp (fun h => Filter.Eventually.of_forall fun _ => h)
      fun h => Filter.Eventually.of_forall fun _ => h
  · rcases le_total 0 p.leadingCoeff with hl | hl
    · exact .inl (((tendsto_atTop_of_leadingCoeff_nonneg h hl).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop 0)
    · exact .inr (((tendsto_atBot_of_leadingCoeff_nonpos h hl).comp
        tendsto_natCast_atTop_atTop).eventually_le_atBot 0)

end Polynomial
