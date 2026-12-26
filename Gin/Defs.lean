module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Matrix.Mul
public import Mathlib.NumberTheory.Real.Irrational

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Gin/Challenge.lean`. This module imports exactly what the Challenge imports: Mathlib. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS

namespace Gin

open Finset Matrix

universe u v w

/-! ### Graphs with node features -/

section Graphs

variable {V : Type v} [Fintype V] {α : Type u}

/-- `{{h u : u ∈ 𝒩(v)}}`, the multiset of the values of `h` on the neighbors of `v`. -/
noncomputable def nbhd (G : SimpleGraph V) (h : V → α) (v : V) : Multiset α :=
  open Classical in ({u | G.Adj v u} : Finset V).val.map h

/-- `{{h v : v ∈ G}}`, the multiset of the values of `h` on all the nodes. -/
def nodes (h : V → α) : Multiset α := (univ : Finset V).val.map h

/-- An isomorphism of the graphs that respects the node features. -/
def Isomorphic {V₁ : Type v} {V₂ : Type w} (G₁ : SimpleGraph V₁) (x₁ : V₁ → α)
    (G₂ : SimpleGraph V₂) (x₂ : V₂ → α) : Prop :=
  ∃ e : G₁ ≃g G₂, ∀ v, x₂ (e v) = x₁ v

end Graphs

/-! ### Graph neural networks -/

section Networks

variable {V : Type v} [Fintype V]

/-- The layers of a graph neural network, Equation (2.1). The input features are in `H 0`, and the
features that the `k`-th layer computes in `H k`; `aggregate k` and `combine k` are the paper's
`AGGREGATE^(k+1)` and `COMBINE^(k+1)`. A network with `K` layers uses the first `K` of them. -/
structure GNN (H : ℕ → Type u) where
  /-- The type of the aggregated features `a_v^(k+1)`. -/
  A : ℕ → Type u
  /-- `a_v^(k+1) = AGGREGATE^(k+1) {{h_u^(k) : u ∈ 𝒩(v)}}`. -/
  aggregate : ∀ k, Multiset (H k) → A k
  /-- `h_v^(k+1) = COMBINE^(k+1) (h_v^(k), a_v^(k+1))`. -/
  combine : ∀ k, H k → A k → H (k + 1)

/-- `h_v^(k)`, the feature of the node `v` after `k` layers, with `h_v^(0) = x v`. -/
noncomputable def GNN.feature {H : ℕ → Type u} (N : GNN H) (G : SimpleGraph V) (x : V → H 0) :
    ∀ k, V → H k
  | 0 => x
  | k + 1 => fun v =>
      N.combine k (N.feature G x k v) (N.aggregate k (nbhd G (N.feature G x k) v))

/-- `h_G = READOUT {{h_v^(K) : v ∈ G}}`, Equation (2.4): the embedding of a graph by the network with
`K` layers. -/
noncomputable def GNN.embed {H : ℕ → Type u} (N : GNN H) {K : ℕ} {β : Type w}
    (readout : Multiset (H K) → β) (G : SimpleGraph V) (x : V → H 0) : β :=
  readout (nodes (N.feature G x K))

/-- The space of the features `h_v^(k)`: the range of the `k`-th layer on the features of the space
before it, with at most `B` neighbors. -/
def GNN.space {H : ℕ → Type u} (N : GNN H) (B : ℕ) : ∀ k, Set (H k)
  | 0 => Set.univ
  | k + 1 => {h | ∃ c ∈ N.space B k, ∃ X : Multiset (H k), (∀ a ∈ X, a ∈ N.space B k) ∧
      X.card ≤ B ∧ N.combine k c (N.aggregate k X) = h}

end Networks

/-! ### The Weisfeiler–Lehman test -/

section WeisfeilerLehman

variable {V : Type v} [Fintype V] {𝒳 : Type u}

/-- The (1-dimensional) Weisfeiler–Lehman test on graphs with node features in `𝒳`. The test starts
from the features, and its hash functions give different labels to different pairs of a label and a
multiset of labels. -/
structure WLTest (𝒳 : Type u) where
  /-- The labels after `k` iterations. -/
  Label : ℕ → Type u
  /-- The label of a node feature. -/
  init : 𝒳 → Label 0
  init_injective : Function.Injective init
  /-- The hash function of the iteration `k + 1`. -/
  hash : ∀ k, Label k × Multiset (Label k) → Label (k + 1)
  hash_injective : ∀ k, Function.Injective (hash k)

/-- `l_v^(k)`, the label of the node `v` after `k` iterations:
`l_v^(k+1) = hash (l_v^(k), {{l_u^(k) : u ∈ 𝒩(v)}})`. -/
noncomputable def WLTest.label (T : WLTest 𝒳) (G : SimpleGraph V) (x : V → 𝒳) :
    ∀ k, V → T.Label k
  | 0 => fun v => T.init (x v)
  | k + 1 => fun v => T.hash k (T.label G x k v, nbhd G (T.label G x k) v)

/-- At the iteration `k`, the test decides that the two graphs are not isomorphic: the labels of
their nodes differ, as multisets. -/
def WLTest.DecidesAt (T : WLTest 𝒳) (k : ℕ) {V₁ : Type v} {V₂ : Type w} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (x₁ : V₁ → 𝒳) (G₂ : SimpleGraph V₂) (x₂ : V₂ → 𝒳) : Prop :=
  nodes (T.label G₁ x₁ k) ≠ nodes (T.label G₂ x₂ k)

open Classical in
/-- The Weisfeiler–Lehman subtree kernel with `K` iterations: the inner product of the vectors that
count, for each iteration `k ≤ K` and each label, the nodes with this label. The product of two counts
is the number of pairs of nodes with this label. -/
noncomputable def WLTest.kernel (T : WLTest 𝒳) (K : ℕ) {V₁ : Type v} {V₂ : Type w} [Fintype V₁]
    [Fintype V₂] (G₁ : SimpleGraph V₁) (x₁ : V₁ → 𝒳) (G₂ : SimpleGraph V₂) (x₂ : V₂ → 𝒳) : ℕ :=
  ∑ k ∈ range (K + 1), #{p : V₁ × V₂ | T.label G₁ x₁ k p.1 = T.label G₂ x₂ k p.2}

end WeisfeilerLehman

/-! ### Aggregators -/

section Aggregators

variable {𝒳 : Type u} {ι : Type w}

/-- `∑ x ∈ X, f x`. -/
def sumPool (f : 𝒳 → ι → ℝ) (X : Multiset 𝒳) : ι → ℝ := (X.map f).sum

/-- `(1 / |X|) ∑ x ∈ X, f x`. -/
noncomputable def meanPool (f : 𝒳 → ι → ℝ) (X : Multiset 𝒳) : ι → ℝ :=
  (X.card : ℝ)⁻¹ • sumPool f X

/-- `max x ∈ X, f x`, the elementwise maximum of a nonempty multiset. -/
noncomputable def maxPool (f : 𝒳 → ι → ℝ) (X : Multiset 𝒳) : ι → ℝ :=
  fun i => sSup {r | ∃ x ∈ X, f x i = r}

open Classical in
/-- Two nonempty multisets with the same proportion of each element. -/
def SameDistribution (X₁ X₂ : Multiset 𝒳) : Prop :=
  ∀ x, (X₁.count x : ℚ) / X₁.card = X₂.count x / X₂.card

variable {H : ℕ → Type} {m : ℕ → Type}

/-- The networks that aggregate by the mean of `f`, with any function to combine. -/
noncomputable def meanGNN (f : ∀ k, H k → m k → ℝ) (φ : ∀ k, H k → (m k → ℝ) → H (k + 1)) :
    GNN H where
  A k := m k → ℝ
  aggregate k := meanPool (f k)
  combine := φ

/-- The networks that aggregate by the elementwise maximum of `f`, with any function to combine. The
pooling variant of GraphSAGE, Equation (2.2), has `f h = ReLU(W h)`. -/
noncomputable def maxGNN (f : ∀ k, H k → m k → ℝ) (φ : ∀ k, H k → (m k → ℝ) → H (k + 1)) :
    GNN H where
  A k := m k → ℝ
  aggregate k := maxPool (f k)
  combine := φ

/-- The networks that aggregate by the mean of `f` over the node and its neighbors, followed by any
function. The graph convolutional network, Equation (2.3), has `f h = h` and `φ h = ReLU(W h)`. -/
noncomputable def closedMeanGNN (f : ∀ k, H k → m k → ℝ) (φ : ∀ k, (m k → ℝ) → H (k + 1)) :
    GNN H where
  A k := Multiset (H k)
  aggregate _ X := X
  combine k h X := φ k (meanPool (f k) (h ::ₘ X))

end Aggregators

/-! ### Perceptrons and the Graph Isomorphism Network -/

section Perceptrons

/-- `ReLU(x)_i = max(0, x_i)`. -/
def relu {ι : Type*} (x : ι → ℝ) (i : ι) : ℝ := max 0 (x i)

/-- A multi-layer perceptron with two layers, `x ↦ W₂ ReLU(W₁ x + b₁) + b₂`, with any number of hidden
units. -/
def IsTwoLayerMLP {m n : ℕ} (F : (Fin m → ℝ) → Fin n → ℝ) : Prop :=
  ∃ (l : ℕ) (W₁ : Matrix (Fin l) (Fin m) ℝ) (b₁ : Fin l → ℝ) (W₂ : Matrix (Fin n) (Fin l) ℝ)
    (b₂ : Fin n → ℝ), F = fun x => W₂ *ᵥ relu (W₁ *ᵥ x + b₁) + b₂

/-- The multi-layer perceptrons with any number of layers, and rectified linear units between them. -/
inductive IsMLP : ∀ {m n : ℕ}, ((Fin m → ℝ) → Fin n → ℝ) → Prop
  | affine {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) : IsMLP fun x => W *ᵥ x + b
  | layer {m l n : ℕ} {F : (Fin l → ℝ) → Fin n → ℝ} (W : Matrix (Fin l) (Fin m) ℝ) (b : Fin l → ℝ) :
      IsMLP F → IsMLP fun x => F (relu (W *ᵥ x + b))

/-- The dimensions of the features: `m` for the input, `d k` after the layer `k + 1`. -/
def width (m : ℕ) (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => m
  | k + 1 => d k

/-- The Graph Isomorphism Network, Equation (4.1):
`h_v^(k+1) = MLP^(k+1) ((1 + ε^(k+1)) h_v^(k) + ∑ u ∈ 𝒩(v), h_u^(k))`. -/
def gin {d : ℕ → ℕ} (ε : ℕ → ℝ) (mlp : ∀ k, (Fin (d k) → ℝ) → Fin (d (k + 1)) → ℝ) :
    GNN fun k => Fin (d k) → ℝ where
  A k := Fin (d k) → ℝ
  aggregate _ := Multiset.sum
  combine k h a := mlp k ((1 + ε k) • h + a)

/-- The embedding of a graph by GIN, Equation (4.2) with the sum as `READOUT`: the concatenation of
the sums of the node features over the layers `k = 0, 1, …, K`. -/
noncomputable def ginEmbed {V : Type v} [Fintype V] {d : ℕ → ℕ} (ε : ℕ → ℝ)
    (mlp : ∀ k, (Fin (d k) → ℝ) → Fin (d (k + 1)) → ℝ) (K : ℕ) (G : SimpleGraph V)
    (x : V → Fin (d 0) → ℝ) (k : Fin (K + 1)) : Fin (d k) → ℝ :=
  ∑ v, (gin ε mlp).feature G x k v

/-- The one-hot encoding of a feature with `m` possible values. -/
def oneHot {m : ℕ} (i : Fin m) : Fin m → ℝ := Pi.single i 1

end Perceptrons

end Gin

-- END SHARED DEFINITIONS
