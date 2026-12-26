module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Matrix.Mul
public import Mathlib.NumberTheory.Real.Irrational

/-! # Xu, Hu, Leskovec, Jegelka 2019: the statements of record

K. Xu, W. Hu, J. Leskovec, S. Jegelka, *How Powerful are Graph Neural Networks?*, ICLR 2019,
<https://arxiv.org/abs/1810.00826>.

The paper compares graph neural networks (GNN) with the Weisfeiler–Lehman (WL) test of graph isomorphism.
The theorems below are its numbered results, the claims of its text that make up its main conclusions, and
some facts about them that the paper does not state, among them two counterexamples. They have `sorry`
proofs. The numbers are the paper's.

* A graph is a simple graph on a finite set of nodes `V`, with a feature for each node. A neighborhood is
  a multiset (`nbhd`), and may be empty. A GNN is a sequence of functions `AGGREGATE` and `COMBINE` with
  any spaces of features (`GNN`), and its layers are numbered from `0`. A graph is embedded by a function
  of the multiset of the features of its nodes, the readout.
* The WL test (`WLTest`) may use any injective hash functions. It decides at the iteration `k` that two
  graphs are not isomorphic when the multisets of their labels differ (`DecidesAt`). `wl_isomorphic` and
  `wl_hash` tie this definition to what is known about the test: it is sound, and the choice of the hash
  functions does not matter.
* `lemma2` and `theorem3`: a GNN is at most as powerful as the test, and as powerful when its functions are
  injective. `lemma4`: countability propagates across the layers. `wl_iterations`: a number of
  iterations that is enough.
* `lemma5` and `corollary6`: universal functions of multisets, and of a feature and a multiset, of at most
  `B` elements.
* `gin_power`, `gin_maximally_powerful` and `gin_kernel`: the Graph Isomorphism Network generalizes the WL
  test and the WL subtree kernel, and no GNN is more powerful. The perceptrons are exact, not approximate,
  so the features of the nodes have finitely many values, as the one-hot encodings of Section 4.1 do, and
  the graphs are bounded, as the multisets of Corollary 6 are: at most `B` nodes, for networks with one
  hidden feature for each node, or degrees at most `B`, in `gin_kernel`. `gin_not_all_graphs` shows that
  some bound is needed. The embedding is the concatenation of the sums over the layers `0, …, K`.
* `lemma7` and `perceptron_less_powerful`: perceptrons with one layer and no bias.
* `mean_max_unlabeled` and `mean_max_less_powerful`: networks that aggregate by means or by maxima. In the
  first, no node is isolated, since the mean and the maximum of an empty multiset are not defined.
* `corollary8` corrects the paper, which says that two multisets with the same distribution are `(S, m)`
  and `(S, k · m)` for an integer `k`. The factor is a rational number: `corollary8_integer` has a
  counterexample to the integer.
* `corollary9`: the maximum determines the underlying set.
* `gin_zero_less_powerful`: the claim of a footnote of Section 7. -/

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

namespace GinChallenge

open Gin Finset Matrix

section Test

variable {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]

/-- **The test is sound.** The Weisfeiler–Lehman test never decides that two isomorphic graphs are not
isomorphic. -/
theorem wl_isomorphic {𝒳 : Type} (T : WLTest 𝒳) {G₁ : SimpleGraph V₁} {x₁ : V₁ → 𝒳}
    {G₂ : SimpleGraph V₂} {x₂ : V₂ → 𝒳} (h : Isomorphic G₁ x₁ G₂ x₂) (k : ℕ) :
    ¬ T.DecidesAt k G₁ x₁ G₂ x₂ := by
  sorry

/-- **The hash functions do not matter.** Two tests, with their own injective hash functions, make the
same decision at each iteration. -/
theorem wl_hash {𝒳 : Type} (T T' : WLTest 𝒳) (k : ℕ) (G₁ : SimpleGraph V₁) (x₁ : V₁ → 𝒳)
    (G₂ : SimpleGraph V₂) (x₂ : V₂ → 𝒳) :
    T.DecidesAt k G₁ x₁ G₂ x₂ ↔ T'.DecidesAt k G₁ x₁ G₂ x₂ := by
  sorry

/-- **Section 4, the number of iterations.** On graphs with at most `B` nodes, the Weisfeiler–Lehman
test makes its decision within `2 B` iterations. In Theorem 3 the paper asks for "a sufficient number of GNN
layers", without a number. -/
theorem wl_iterations {𝒳 : Type} (T : WLTest 𝒳) {B : ℕ} (h₁ : Fintype.card V₁ ≤ B)
    (h₂ : Fintype.card V₂ ≤ B) (G₁ : SimpleGraph V₁) (x₁ : V₁ → 𝒳) (G₂ : SimpleGraph V₂)
    (x₂ : V₂ → 𝒳) (h : ∃ k, T.DecidesAt k G₁ x₁ G₂ x₂) :
    ∃ k ≤ 2 * B, T.DecidesAt k G₁ x₁ G₂ x₂ := by
  sorry

/-- **Lemma 2.** If a graph neural network with `K` layers maps two non-isomorphic graphs to different
embeddings, then the Weisfeiler–Lehman test also decides that they are not isomorphic, at the
iteration `K`. -/
theorem lemma2 {H : ℕ → Type} (T : WLTest (H 0)) (N : GNN H) {K n : ℕ}
    (readout : Multiset (H K) → Fin n → ℝ) {G₁ : SimpleGraph V₁} {x₁ : V₁ → H 0}
    {G₂ : SimpleGraph V₂} {x₂ : V₂ → H 0} (_hG : ¬ Isomorphic G₁ x₁ G₂ x₂)
    (h : N.embed readout G₁ x₁ ≠ N.embed readout G₂ x₂) : T.DecidesAt K G₁ x₁ G₂ x₂ := by
  sorry

/-- **Theorem 3.** Let the functions `f` that aggregate the features of the neighbors and the functions
`φ` that combine the result with the feature of the node be injective, and the readout too. If the
Weisfeiler–Lehman test decides that two graphs are not isomorphic at the iteration `k`, then the
network with any number `K ≥ k` of layers maps them to different embeddings. -/
theorem theorem3 {H : ℕ → Type} (T : WLTest (H 0)) (N : GNN H)
    (hf : ∀ k, Function.Injective (N.aggregate k))
    (hφ : ∀ k, Function.Injective fun p : H k × N.A k => N.combine k p.1 p.2)
    {k K n : ℕ} (hK : k ≤ K) (readout : Multiset (H K) → Fin n → ℝ)
    (hr : Function.Injective readout) {G₁ : SimpleGraph V₁} {x₁ : V₁ → H 0}
    {G₂ : SimpleGraph V₂} {x₂ : V₂ → H 0} (h : T.DecidesAt k G₁ x₁ G₂ x₂) :
    N.embed readout G₁ x₁ ≠ N.embed readout G₂ x₂ := by
  sorry

/-- **Lemma 4.** If the space of the input features is countable, then so is the space of the features
that each layer computes: the range of the layer on neighborhoods of bounded size, and the set of the
features of all the nodes of all the finite graphs. -/
theorem lemma4 {H : ℕ → Type} [Countable (H 0)] (N : GNN H) (k : ℕ) :
    (∀ B, (N.space B k).Countable) ∧
      {h | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x : V → H 0) (v : V),
        N.feature G x k v = h}.Countable := by
  sorry

end Test

section Network

variable {𝒳 : Type}

/-- **Lemma 5.** On a countable `𝒳` there is `f` such that the sum `∑ x ∈ X, f x` is different for each
multiset `X` of bounded size, and every function `g` of such multisets is `φ (∑ x ∈ X, f x)` for some
`φ`. -/
theorem lemma5 [Countable 𝒳] {n : ℕ} (hn : 0 < n) (B : ℕ) :
    ∃ f : 𝒳 → Fin n → ℝ, Set.InjOn (sumPool f) {X | X.card ≤ B} ∧
      ∀ {β : Type} [Nonempty β] (g : Multiset 𝒳 → β), ∃ φ : (Fin n → ℝ) → β,
        ∀ X, X.card ≤ B → g X = φ (sumPool f X) := by
  sorry

/-- **Corollary 6.** On a countable `𝒳` there is `f` such that, for infinitely many `ε`, all the
irrational numbers among them, `(1 + ε) f c + ∑ x ∈ X, f x` is different for each pair of an element `c`
and a multiset `X` of bounded size, and every function `g` of such pairs is
`φ ((1 + ε) f c + ∑ x ∈ X, f x)` for some `φ`. -/
theorem corollary6 [Countable 𝒳] {n : ℕ} (hn : 0 < n) (B : ℕ) :
    ∃ (f : 𝒳 → Fin n → ℝ) (S : Set ℝ), S.Infinite ∧ {ε | Irrational ε} ⊆ S ∧ ∀ ε ∈ S,
      Set.InjOn (fun p : 𝒳 × Multiset 𝒳 => (1 + ε) • f p.1 + sumPool f p.2) {p | p.2.card ≤ B} ∧
      ∀ {β : Type} [Nonempty β] (g : 𝒳 → Multiset 𝒳 → β), ∃ φ : (Fin n → ℝ) → β,
        ∀ c X, X.card ≤ B → g c X = φ ((1 + ε) • f c + sumPool f X) := by
  sorry

/-- **Section 4.2, the power of GIN.** Let the node features be one-hot encodings of `m` values, and
let each `ε^(k)` be irrational. There are multi-layer perceptrons with two layers such that, for all
graphs with at most `B` nodes and every number `K` of layers, GIN maps two graphs to different embeddings
if and only if the Weisfeiler–Lehman test decides within `K` iterations that they are not isomorphic.
The networks have one hidden feature for each node. -/
theorem gin_power {m : ℕ} (T : WLTest (Fin m)) (B : ℕ) {ε : ℕ → ℝ} (hε : ∀ k, Irrational (ε k)) :
    ∃ mlp : ∀ k, (Fin (width m (fun _ => 1) k) → ℝ) → Fin (width m (fun _ => 1) (k + 1)) → ℝ,
      (∀ k, IsTwoLayerMLP (mlp k)) ∧
      ∀ {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] (G₁ : SimpleGraph V₁) (x₁ : V₁ → Fin m)
        (G₂ : SimpleGraph V₂) (x₂ : V₂ → Fin m) (K : ℕ),
        Fintype.card V₁ ≤ B → Fintype.card V₂ ≤ B →
        (ginEmbed ε mlp K G₁ (fun v => oneHot (x₁ v)) ≠
            ginEmbed ε mlp K G₂ (fun v => oneHot (x₂ v)) ↔
          ∃ k ≤ K, T.DecidesAt k G₁ x₁ G₂ x₂) := by
  sorry

/-- **Section 4.1, GIN is maximally powerful.** With one-hot encodings of `m` values and irrational
`ε^(k)`, there are perceptrons such that GIN tells apart every two graphs with at most `B` nodes that any
graph neural network with the same input and the same number of layers tells apart, whatever its layers and
its readout. -/
theorem gin_maximally_powerful {m : ℕ} (B : ℕ) {ε : ℕ → ℝ} (hε : ∀ k, Irrational (ε k)) :
    ∃ mlp : ∀ k, (Fin (width m (fun _ => 1) k) → ℝ) → Fin (width m (fun _ => 1) (k + 1)) → ℝ,
      (∀ k, IsTwoLayerMLP (mlp k)) ∧
      ∀ {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] (G₁ : SimpleGraph V₁) (x₁ : V₁ → Fin m)
        (G₂ : SimpleGraph V₂) (x₂ : V₂ → Fin m), Fintype.card V₁ ≤ B → Fintype.card V₂ ≤ B →
        ∀ {H : ℕ → Type} (N : GNN H) (e : Fin m → H 0) {K : ℕ} {β : Type}
          (readout : Multiset (H K) → β),
          N.embed readout G₁ (fun v => e (x₁ v)) ≠ N.embed readout G₂ (fun v => e (x₂ v)) →
          ginEmbed ε mlp K G₁ (fun v => oneHot (x₁ v)) ≠
            ginEmbed ε mlp K G₂ (fun v => oneHot (x₂ v)) := by
  sorry

/-- **Section 4.2, no GIN for all graphs.** For every GIN whose perceptrons have rectified linear units,
whatever their size, and for every number of layers, there are two graphs, with one feature at all the
nodes, that the network maps to the same embedding and that the Weisfeiler–Lehman test tells apart at the
first iteration. Without any bound on the graphs, `gin_power` and `gin_kernel` are false. -/
theorem gin_not_all_graphs {d : ℕ → ℕ} (ε : ℕ → ℝ)
    {mlp : ∀ k, (Fin (d k) → ℝ) → Fin (d (k + 1)) → ℝ} (hmlp : ∀ k, IsMLP (mlp k)) (a : Fin (d 0) → ℝ)
    (K : ℕ) :
    ∃ (V₁ V₂ : Type) (_ : Fintype V₁) (_ : Fintype V₂) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
      (∀ {𝒳 : Type} (T : WLTest 𝒳) (b : 𝒳), T.DecidesAt 1 G₁ (fun _ => b) G₂ fun _ => b) ∧
      ginEmbed ε mlp K G₁ (fun _ => a) = ginEmbed ε mlp K G₂ fun _ => a := by
  sorry

/-- **Section 4.2, the test and the subtree kernel.** With the same inputs as in `gin_power`, there are
perceptrons such that, for all graphs with degrees at most `B` and any number of nodes, GIN maps two
graphs to different embeddings if and only if the Weisfeiler–Lehman test decides within `K` iterations
that they are not isomorphic, and the inner product of their embeddings is the Weisfeiler–Lehman subtree
kernel. -/
theorem gin_kernel {m : ℕ} (T : WLTest (Fin m)) (B : ℕ) {ε : ℕ → ℝ} (hε : ∀ k, Irrational (ε k)) :
    ∃ (d : ℕ → ℕ) (mlp : ∀ k, (Fin (width m d k) → ℝ) → Fin (width m d (k + 1)) → ℝ),
      (∀ k, IsTwoLayerMLP (mlp k)) ∧
      ∀ {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] (G₁ : SimpleGraph V₁) (x₁ : V₁ → Fin m)
        (G₂ : SimpleGraph V₂) (x₂ : V₂ → Fin m) (K : ℕ),
        (∀ v, (G₁.neighborSet v).ncard ≤ B) → (∀ v, (G₂.neighborSet v).ncard ≤ B) →
        (ginEmbed ε mlp K G₁ (fun v => oneHot (x₁ v)) ≠
            ginEmbed ε mlp K G₂ (fun v => oneHot (x₂ v)) ↔ ∃ k ≤ K, T.DecidesAt k G₁ x₁ G₂ x₂) ∧
        ∑ k, ginEmbed ε mlp K G₁ (fun v => oneHot (x₁ v)) k ⬝ᵥ
            ginEmbed ε mlp K G₂ (fun v => oneHot (x₂ v)) k = T.kernel K G₁ x₁ G₂ x₂ := by
  sorry

end Network

section LessPowerful

/-- **Lemma 7.** There are two different finite multisets `X₁` and `X₂` such that
`∑ x ∈ X₁, ReLU(W x) = ∑ x ∈ X₂, ReLU(W x)` for every linear map `W`. The entries of their elements can be
positive. -/
theorem lemma7 (m : ℕ) : ∃ X₁ X₂ : Multiset (Fin m → ℝ), X₁ ≠ X₂ ∧ (∀ x ∈ X₁ + X₂, ∀ i, 0 < x i) ∧
    ∀ (n : ℕ) (W : Matrix (Fin n) (Fin m) ℝ),
      sumPool (fun x => relu (W *ᵥ x)) X₁ = sumPool (fun x => relu (W *ᵥ x)) X₂ := by
  sorry

/-- **Section 5, less powerful than the test.** There are two graphs, whose nodes have the features `y`
and `2 y`, that the Weisfeiler–Lehman test tells apart when `y ≠ 0`, and that no network with perceptrons
with one layer and no bias in the place of the multi-layer perceptrons of GIN tells apart, whatever `ε`,
the weights, the number of layers and the readout. -/
theorem perceptron_less_powerful : ∃ (V : Type) (_ : Fintype V) (G₁ G₂ : SimpleGraph V) (t : V → ℕ),
    (∀ v, t v = 1 ∨ t v = 2) ∧
    (∀ {m : ℕ} (y : Fin m → ℝ), y ≠ 0 → ∀ T : WLTest (Fin m → ℝ),
      T.DecidesAt 1 G₁ (fun v => (t v : ℝ) • y) G₂ fun v => (t v : ℝ) • y) ∧
    ∀ {d : ℕ → ℕ} (ε : ℕ → ℝ) (W : ∀ k, Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ) (y : Fin (d 0) → ℝ)
      (K : ℕ), nodes ((gin ε fun k x => relu (W k *ᵥ x)).feature G₁ (fun v => (t v : ℝ) • y) K) =
        nodes ((gin ε fun k x => relu (W k *ᵥ x)).feature G₂ (fun v => (t v : ℝ) • y) K) := by
  sorry

/-- **Section 5.2, mean and max-pooling.** On graphs without isolated nodes whose nodes all have the
same feature `a`, a network that aggregates by means, or by maxima, gives one feature to all the nodes of
all the graphs. -/
theorem mean_max_unlabeled {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] {H : ℕ → Type} {m : ℕ → Type}
    (f : ∀ k, H k → m k → ℝ) (φ : ∀ k, H k → (m k → ℝ) → H (k + 1)) (a : H 0) {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (h₁ : ∀ v, ∃ u, G₁.Adj v u) (h₂ : ∀ v, ∃ u, G₂.Adj v u) (k : ℕ)
    (v₁ : V₁) (v₂ : V₂) :
    (meanGNN f φ).feature G₁ (fun _ => a) k v₁ = (meanGNN f φ).feature G₂ (fun _ => a) k v₂ ∧
      (maxGNN f φ).feature G₁ (fun _ => a) k v₁ = (maxGNN f φ).feature G₂ (fun _ => a) k v₂ := by
  sorry

/-- **Section 5, less powerful than the test.** The Weisfeiler–Lehman test tells apart two graphs that
no network aggregating by means or by maxima tells apart, whatever its readout. The mean is over the
neighbors, or over the node and its neighbors, as in the graph convolutional network of Equation (2.3). -/
theorem mean_max_less_powerful : ∃ (V : Type) (_ : Fintype V) (G₁ G₂ : SimpleGraph V),
    (∀ {𝒳 : Type} (T : WLTest 𝒳) (a : 𝒳), ∃ k, T.DecidesAt k G₁ (fun _ => a) G₂ (fun _ => a)) ∧
    ∀ {H : ℕ → Type} {m : ℕ → Type} (f : ∀ k, H k → m k → ℝ)
      (φ : ∀ k, H k → (m k → ℝ) → H (k + 1)) (a : H 0) (K : ℕ),
      nodes ((meanGNN f φ).feature G₁ (fun _ => a) K) =
        nodes ((meanGNN f φ).feature G₂ (fun _ => a) K) ∧
      nodes ((maxGNN f φ).feature G₁ (fun _ => a) K) =
        nodes ((maxGNN f φ).feature G₂ (fun _ => a) K) ∧
      ∀ ψ : ∀ k, (m k → ℝ) → H (k + 1),
        nodes ((closedMeanGNN f ψ).feature G₁ (fun _ => a) K) =
          nodes ((closedMeanGNN f ψ).feature G₂ (fun _ => a) K) := by
  sorry

/-- **Corollary 8**, corrected. On a countable `𝒳` there is `f` such that the means of `f` over two
nonempty multisets are equal if and only if the multisets have the same distribution. That is, for
`|X₁| ≤ |X₂|`, the multiplicities in `X₂` are those in `X₁` times a rational number `q ≥ 1`. The paper
says an integer. -/
theorem corollary8 {𝒳 : Type} [Countable 𝒳] {n : ℕ} (hn : 0 < n) :
    (∃ f : 𝒳 → Fin n → ℝ, ∀ X₁ X₂ : Multiset 𝒳, X₁ ≠ 0 → X₂ ≠ 0 →
      (meanPool f X₁ = meanPool f X₂ ↔ SameDistribution X₁ X₂)) ∧
    ∀ X₁ X₂ : Multiset 𝒳, X₁ ≠ 0 → X₁.card ≤ X₂.card → (SameDistribution X₁ X₂ ↔
      ∃ q : ℚ, 1 ≤ q ∧ open Classical in ∀ x, (X₂.count x : ℚ) = q * X₁.count x) := by
  sorry

/-- **The integer of Corollary 8.** Two multisets can have the same distribution when neither is a
repetition of the other. -/
theorem corollary8_integer : ∃ X₁ X₂ : Multiset (Fin 2), X₁ ≠ 0 ∧ X₁.card ≤ X₂.card ∧
    SameDistribution X₁ X₂ ∧ ¬ ∃ k : ℕ, X₂ = k • X₁ := by
  sorry

/-- **Corollary 9.** On a countable `𝒳` there is `f`, with values in the sequences of real numbers, such
that the elementwise maxima of `f` over two nonempty multisets are equal if and only if the multisets
have the same underlying set. -/
theorem corollary9 {𝒳 : Type} [Countable 𝒳] : ∃ f : 𝒳 → ℕ → ℝ, ∀ X₁ X₂ : Multiset 𝒳, X₁ ≠ 0 →
    X₂ ≠ 0 → (maxPool f X₁ = maxPool f X₂ ↔ ∀ x, x ∈ X₁ ↔ x ∈ X₂) := by
  sorry

/-- **Section 7, GIN-ε and GIN-0.** There are two graphs that a GIN with some `ε` and perceptrons with
two layers maps to different embeddings, and that no GIN with `ε = 0` tells apart, with any input
vectors, any functions in the place of the perceptrons and any readout of the multiset of the features. -/
theorem gin_zero_less_powerful : ∃ (V : Type) (_ : Fintype V) (G₁ G₂ : SimpleGraph V)
    (x₁ x₂ : V → Fin 2),
    (∃ (d : ℕ → ℕ) (ε : ℕ → ℝ) (mlp : ∀ k, (Fin (width 2 d k) → ℝ) → Fin (width 2 d (k + 1)) → ℝ)
      (K : ℕ), (∀ k, IsTwoLayerMLP (mlp k)) ∧
      ginEmbed ε mlp K G₁ (fun v => oneHot (x₁ v)) ≠ ginEmbed ε mlp K G₂ (fun v => oneHot (x₂ v))) ∧
    ∀ (d : ℕ → ℕ) (mlp : ∀ k, (Fin (d k) → ℝ) → Fin (d (k + 1)) → ℝ) (e : Fin 2 → Fin (d 0) → ℝ)
      (k : ℕ), nodes ((gin 0 mlp).feature G₁ (fun v => e (x₁ v)) k) =
        nodes ((gin 0 mlp).feature G₂ (fun v => e (x₂ v)) k) := by
  sorry

end LessPowerful

end GinChallenge
