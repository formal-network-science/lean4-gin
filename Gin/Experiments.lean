module

public import Gin.Powerful.Network

/-! # Section 7: GIN-ε and GIN-0 -/

@[expose] public section

namespace Gin

open Finset

/-- The cycle with four nodes in the order `0, 2, 1, 3`: every node of `{0, 1}` is adjacent to every node of
`{2, 3}`. With the features of `halves`, the features alternate around the cycle. -/
def alternatingCycle : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun i j =>
  (i, j) ∈ ([(0, 2), (0, 3), (1, 2), (1, 3)] : List (Fin 4 × Fin 4))

/-- The cycle with four nodes in the order `0, 1, 2, 3`. With the features of `halves`, each node has a
neighbor with its own feature and one with the other. -/
def pairedCycle : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun i j =>
  (i, j) ∈ ([(0, 1), (1, 2), (2, 3), (0, 3)] : List (Fin 4 × Fin 4))

instance : DecidableRel alternatingCycle.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidableRel pairedCycle.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The node features of the two cycles: `0` on the nodes `0` and `1`, and `1` on the nodes `2` and `3`. -/
def halves : Fin 4 → Fin 2 := ![0, 0, 1, 1]

theorem sum_nbhd_alternatingCycle {M : Type*} [AddCommMonoid M] (h : Fin 4 → M) (v : Fin 4) :
    (nbhd alternatingCycle h v).sum = if v < 2 then h 2 + h 3 else h 0 + h 1 := by
  rw [sum_nbhd]
  have : ∀ v : Fin 4, ({u | alternatingCycle.Adj v u} : Finset (Fin 4)) =
      if v < 2 then {2, 3} else {0, 1} := by decide
  rw [this v]
  split_ifs <;> exact sum_pair (by decide)

theorem sum_nbhd_pairedCycle {M : Type*} [AddCommMonoid M] (h : Fin 4 → M) (v : Fin 4) :
    (nbhd pairedCycle h v).sum = if v = 0 ∨ v = 2 then h 1 + h 3 else h 0 + h 2 := by
  rw [sum_nbhd]
  have : ∀ v : Fin 4, ({u | pairedCycle.Adj v u} : Finset (Fin 4)) =
      if v = 0 ∨ v = 2 then {1, 3} else {0, 2} := by decide
  rw [this v]
  split_ifs <;> exact sum_pair (by decide)

/-- The features of GIN-0 on the two cycles, after each layer: two vectors `p` and `q`, each on one half
of the nodes, in the same or in the opposite places. -/
theorem gin_zero_features {d : ℕ → ℕ} (mlp : ∀ k, (Fin (d k) → ℝ) → Fin (d (k + 1)) → ℝ)
    (e : Fin 2 → Fin (d 0) → ℝ) (k : ℕ) : ∃ p q : Fin (d k) → ℝ,
      (∀ v, (gin 0 mlp).feature alternatingCycle (fun v => e (halves v)) k v = if v < 2 then p else q) ∧
      ((∀ v, (gin 0 mlp).feature pairedCycle (fun v => e (halves v)) k v = if v < 2 then p else q) ∨
        ∀ v, (gin 0 mlp).feature pairedCycle (fun v => e (halves v)) k v = if v < 2 then q else p) := by
  induction k with
  | zero =>
    have h : ∀ v, e (halves v) = if v < 2 then e 0 else e 1 := by
      intro v; fin_cases v <;> rfl
    exact ⟨e 0, e 1, h, .inl h⟩
  | succ k ih =>
    obtain ⟨p, q, h₁, h₂⟩ := ih
    -- A layer adds the feature of a node to those of its neighbors.
    have hstep : ∀ (G : SimpleGraph (Fin 4)) v,
        (gin 0 mlp).feature G (fun v => e (halves v)) (k + 1) v =
          mlp k ((gin 0 mlp).feature G (fun v => e (halves v)) k v +
            (nbhd G ((gin 0 mlp).feature G (fun v => e (halves v)) k) v).sum) := fun G v => by
      change mlp k ((1 + (0 : ℕ → ℝ) k) • _ + _) = _
      rw [Pi.zero_apply, add_zero, one_smul]
      rfl
    refine ⟨mlp k (p + (q + q)), mlp k (q + (p + p)), fun v => ?_, ?_⟩
    · rw [hstep, sum_nbhd_alternatingCycle, h₁, h₁, h₁, h₁, h₁]
      fin_cases v <;> rfl
    · rcases h₂ with h₂ | h₂
      · right
        intro v
        rw [hstep, sum_nbhd_pairedCycle, h₂, h₂, h₂, h₂, h₂]
        have e₁ : p + (p + q) = q + (p + p) := by abel
        have e₂ : q + (p + q) = p + (q + q) := by abel
        fin_cases v
        · exact congrArg (mlp k) e₁
        · exact congrArg (mlp k) e₁
        · exact congrArg (mlp k) e₂
        · exact congrArg (mlp k) e₂
      · left
        intro v
        rw [hstep, sum_nbhd_pairedCycle, h₂, h₂, h₂, h₂, h₂]
        have e₁ : q + (q + p) = p + (q + q) := by abel
        have e₂ : p + (q + p) = q + (p + p) := by abel
        fin_cases v
        · exact congrArg (mlp k) e₁
        · exact congrArg (mlp k) e₁
        · exact congrArg (mlp k) e₂
        · exact congrArg (mlp k) e₂

/-- The Weisfeiler–Lehman test tells the two cycles apart after one iteration. -/
theorem decidesAt_cycles :
    (WLTest.canonical (Fin 2)).DecidesAt 1 alternatingCycle halves pairedCycle halves := fun h => by
  have h1 := h ▸ mem_nodes.mpr ⟨0, rfl⟩
  obtain ⟨u, hu⟩ := mem_nodes.mp h1
  have h2 : nbhd pairedCycle halves u = nbhd alternatingCycle halves 0 := (Prod.mk.inj hu).2
  have h3 : ∀ u, ({w | pairedCycle.Adj u w} : Finset (Fin 4)).val.map halves ≠
      ({w | alternatingCycle.Adj 0 w} : Finset (Fin 4)).val.map halves := by decide
  exact h3 u (by rw [← nbhd_eq, ← nbhd_eq, h2])

/-- **Section 7, GIN-ε and GIN-0** (`gin:gin-zero`). There are two graphs that a GIN with some `ε` and
perceptrons with two layers maps to different embeddings, and that no GIN with `ε = 0` tells apart, with
any input vectors, any functions in the place of the perceptrons and any readout of the multiset of the
features: the cycles with four nodes whose features are `a, b, a, b` and `a, a, b, b`. The
Weisfeiler–Lehman test tells them apart (`decidesAt_cycles`), so that GIN-0 is strictly less powerful than
the test. -/
theorem gin_zero_less_powerful : ∃ (V : Type) (_ : Fintype V) (G₁ G₂ : SimpleGraph V)
    (x₁ x₂ : V → Fin 2),
    (∃ (d : ℕ → ℕ) (ε : ℕ → ℝ) (mlp : ∀ k, (Fin (width 2 d k) → ℝ) → Fin (width 2 d (k + 1)) → ℝ)
      (K : ℕ), (∀ k, IsTwoLayerMLP (mlp k)) ∧
      ginEmbed ε mlp K G₁ (fun v => oneHot (x₁ v)) ≠ ginEmbed ε mlp K G₂ (fun v => oneHot (x₂ v))) ∧
    ∀ (d : ℕ → ℕ) (mlp : ∀ k, (Fin (d k) → ℝ) → Fin (d (k + 1)) → ℝ) (e : Fin 2 → Fin (d 0) → ℝ)
      (k : ℕ), nodes ((gin 0 mlp).feature G₁ (fun v => e (x₁ v)) k) =
        nodes ((gin 0 mlp).feature G₂ (fun v => e (x₂ v)) k) := by
  refine ⟨Fin 4, inferInstance, alternatingCycle, pairedCycle, halves, halves, ?_, fun d mlp e k => ?_⟩
  · obtain ⟨mlp, hmlp, h⟩ := gin_power (WLTest.canonical (Fin 2)) 4 (ε := fun _ => √2)
      fun _ => irrational_sqrt_two
    exact ⟨fun _ => 1, _, mlp, 1, hmlp, (h _ _ _ _ 1 (by simp) (by simp)).mpr
      ⟨1, le_rfl, decidesAt_cycles⟩⟩
  · obtain ⟨p, q, h₁, h₂⟩ := gin_zero_features mlp e k
    have hnodes : ∀ (g : Fin 4 → Fin (d k) → ℝ) (p q : Fin (d k) → ℝ),
        (∀ v, g v = if v < 2 then p else q) → nodes g = {p, p} + {q, q} := fun g p q hg => by
      rw [funext hg]
      rfl
    rcases h₂ with h₂ | h₂
    · rw [hnodes _ p q h₁, hnodes _ p q h₂]
    · rw [hnodes _ p q h₁, hnodes _ q p h₂, add_comm]

end Gin
