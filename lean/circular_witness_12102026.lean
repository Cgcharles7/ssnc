/-
  Seymour's Second Neighbourhood Conjecture -- Lean 4 / Mathlib development (cleaned).

  STATUS (read before trusting anything below)
  * The conjecture itself is NOT proved here.  The "squeeze" lemmas
    (`seymour_at_third_threshold`, `false_of_counterexample`, `false_of_squeeze_at_third`,
    `seymour_second_neighborhood_of_squeeze`) take as a hypothesis an implication whose
    conclusion is "some vertex is Seymour"; they only do the bookkeeping around it.
    The mathematical content (producing that Seymour vertex at the delta/3 threshold) is still open.
  * `two_seymour_vertices` is not stated as a theorem: see the GAP note at the end of the file.
  * This file was assembled by hand from several overlapping drafts and has NOT been compiled.
    Definitions marked "(added)" were referenced by the drafts but never defined.
-/
import Mathlib

structure FiniteGraph (α : Type*) [DecidableEq α] where
  vertices : Finset α
  edges : Finset (α × α)
  edge_valid : ∀ e ∈ edges, e.1 ∈ vertices ∧ e.2 ∈ vertices

namespace FiniteGraph

/-- Cardinality of a disjoint union.  Wrapper so the one lemma name that has moved
between Mathlib versions lives in a single place. -/
lemma card_union_disj {β : Type*} [DecidableEq β] {s t : Finset β} (h : Disjoint s t) :
    (s ∪ t).card = s.card + t.card := by
  first
    | exact Finset.card_union_of_disjoint h
    | exact Finset.card_disjoint_union h
    | (have h3 := Finset.card_union_add_card_inter s t
       rw [Finset.disjoint_iff_inter_eq_empty.1 h, Finset.card_empty] at h3
       omega)

/-- If `A ⊆ X ∪ Y` with `X, Y` disjoint, `|A| = |A ∩ X| + |A ∩ Y|`. -/
lemma card_eq_inter_add_inter {β : Type*} [DecidableEq β] {A X Y : Finset β}
    (hA : A ⊆ X ∪ Y) (hXY : Disjoint X Y) :
    A.card = (A ∩ X).card + (A ∩ Y).card := by
  have h1 : A = (A ∩ X) ∪ (A ∩ Y) := by
    ext a
    constructor
    · intro ha
      rcases Finset.mem_union.1 (hA ha) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨ha, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨ha, h⟩)
    · intro ha
      rcases Finset.mem_union.1 ha with h | h <;> exact (Finset.mem_inter.1 h).1
  have h2 : Disjoint (A ∩ X) (A ∩ Y) :=
    hXY.mono Finset.inter_subset_right Finset.inter_subset_right
  exact (congrArg Finset.card h1).trans (card_union_disj h2)

/-! ## 1. Primitives -/

section Defs1
variable {α : Type} [DecidableEq α] (G : FiniteGraph α)

/-- Adjacency predicate derived from the edge finset -/
def Adj (u v : α) : Prop := (u, v) ∈ G.edges
instance (u v : α) : Decidable (G.Adj u v) :=
  inferInstanceAs (Decidable ((u, v) ∈ G.edges))
def N1 (u : α) : Finset α := (G.edges.filter (fun e => e.1 = u)).image (fun e => e.2)
def N2 (u : α) : Finset α := ((G.N1 u).biUnion G.N1).filter (fun w => w ≠ u ∧ w ∉ G.N1 u)
def cardN1 (u : α) : Nat := (G.N1 u).card
def cardN2 (u : α) : Nat := (G.N2 u).card
def getN1Finset (u : α) : Finset α := (G.edges.filter (fun e => e.1 = u)).image (fun e => e.2)
def getN2Finset (u : α) : Finset α :=
  let n1 := getN1Finset G u
  let all_n2 := n1.biUnion (fun v => getN1Finset G v)
  all_n2.filter (fun w => w ≠ u ∧ w ∉ n1)
def isSeymour (u : α) : Bool := cardN2 G u ≥ cardN1 G u
def IsSeymour (u : α) : Prop := G.cardN1 u ≤ G.cardN2 u
def isNonSeymour (u : α) : Bool := cardN2 G u < cardN1 G u
def IsIrreflexive  : Prop := ∀ u ∈ G.vertices, ¬ G.Adj u u
def IsAntisymmetric : Prop := ∀ u v, G.Adj u v → G.Adj v u → u = v
/-- An oriented graph is irreflexive and antisymmetric (no 2-cycles) -/
def IsOriented  : Prop := G.IsIrreflexive ∧ G.IsAntisymmetric
def IsSeymourProp  (u : α) : Prop := cardN1 G u ≤ cardN2 G u

abbrev outNeighbors (u : α) : Finset α := G.N1 u

/-- Closed first out-neighbourhood `B₁(u) = {u} ∪ N⁺(u)` (HTML Def 2.3). -/
def B1 (u : α) : Finset α := insert u (G.N1 u)

/-- Transitive triangle `(u, v, w)`: arcs `u → v`, `v → w`, `u → w` (HTML Def 2.2). -/
def IsTransTri (u v w : α) : Prop := G.Adj u v ∧ G.Adj v w ∧ G.Adj u w

/-- A counterexample: oriented, nonempty, and every vertex is non-Seymour. -/
def IsCounterexample : Prop :=
  G.IsOriented ∧
  G.vertices.Nonempty ∧
  ∀ x ∈ G.vertices, isNonSeymour G x
end Defs1

section Lemmas1
variable {α : Type} [DecidableEq α] {G : FiniteGraph α}

/-- v is in the finset N1 u exactly when there is an edge u → v -/
@[simp] lemma mem_N1  {u v : α} :
    v ∈ G.N1 u ↔ G.Adj u v := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, he, hb⟩ := Finset.mem_image.1 h
    obtain ⟨he', ha⟩ := Finset.mem_filter.1 he
    simp only at ha hb
    subst ha; subst hb
    exact he'
  · intro h
    exact Finset.mem_image.2 ⟨(u, v), Finset.mem_filter.2 ⟨h, rfl⟩, rfl⟩

/-- w is a second out-neighbor of u when there is a path u → v → w -/
lemma mem_N2  {u w : α} :
    w ∈ G.N2 u ↔ (∃ v, G.Adj u v ∧ G.Adj v w) ∧ w ≠ u ∧ ¬ G.Adj u w := by
  simp [N2, Finset.mem_biUnion, mem_N1]

/-- If there is an edge u → v, both endpoints are vertices of the graph. -/
lemma Adj.mem_vertices {u v : α} (h : G.Adj u v) :
    u ∈ G.vertices ∧ v ∈ G.vertices :=
  G.edge_valid (u, v) h

/-- Out-neighbors of any vertex are vertices. -/
lemma N1_subset_vertices {u w : α} (h : w ∈ G.N1 u) :
    w ∈ G.vertices := (mem_N1.1 h).mem_vertices.2

/-- If w ∈ G.N2 u, then w ∈ G.vertices -/
lemma N2_subset_vertices {u w : α} (h : w ∈ G.N2 u) :
    w ∈ G.vertices := by
  obtain ⟨⟨v, _, hvw⟩, -, -⟩ := mem_N2.1 h
  exact hvw.mem_vertices.2

/-- No vertex is both a first and a second out-neighbor of u. -/
lemma disjoint_N1_N2 (u : α) : Disjoint (G.N1 u) (G.N2 u) :=
  Finset.disjoint_left.2 fun _ h1 h2 => (mem_N2.1 h2).2.2 (mem_N1.1 h1)

lemma N2_not_mem_self {u : α} : u ∉ G.N2 u := fun h =>
  (mem_N2.1 h).2.1 rfl

/-- Connects the two forms of "Seymour at u": the Bool you can compute and the Prop
you can reason about. -/
lemma isSeymour_iff (u : α) :
    G.isSeymour u = true ↔ G.IsSeymourProp u := by
  simp [isSeymour, IsSeymourProp]

lemma node_out_degree_ge_delta
    (u : α)
    (hu_in : u ∈ G.vertices)
    (delta : Nat)
    (h_min : ∀ x ∈ G.vertices, delta ≤ (G.outNeighbors x).card) :
    delta ≤ (G.outNeighbors u).card :=
  h_min u hu_in

lemma mem_B1 {u w : α} : w ∈ G.B1 u ↔ w = u ∨ G.Adj u w := by
  simp [B1, mem_N1]

/-- HTML Def 2.3: `N⁺⁺(u) = (⋃_{w ∈ N⁺(u)} N⁺(w)) \ B₁(u)`. -/
lemma N2_eq_sdiff (u : α) : G.N2 u = ((G.N1 u).biUnion G.N1) \ G.B1 u := by
  ext w
  simp only [N2, B1, ne_eq, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert]
  tauto

lemma isNonSeymour_iff (u : α) : G.isNonSeymour u = true ↔ G.cardN2 u < G.cardN1 u := by
  simp [isNonSeymour]

lemma not_isSeymour_iff (u : α) : ¬ G.IsSeymour u ↔ G.cardN2 u < G.cardN1 u := by
  unfold IsSeymour
  exact Nat.not_le

end Lemmas1

-- Give FiniteGraph a default (empty) instance
instance {α : Type} [DecidableEq α] : Inhabited (FiniteGraph α) where
  default := {
    vertices := ∅
    edges := ∅
    edge_valid := by
      intro e he
      simp at he
  }

/-! ## 2. Root-free graph notions -/

section Nbrs
variable {α : Type} [DecidableEq α] (G : FiniteGraph α)

/-- Out-neighbors of `u` that are out-neighbors of `v` (for an arc u → v). -/
def interiorNbrs (u v : α) : Finset α := if G.Adj u v then (G.N1 u ∩ G.N1 v) else ∅

/-- Second out-neighbors of `u` that are out-neighbors of `v` (for an arc u → v). -/
def exteriorNbrs (u v : α) : Finset α := if G.Adj u v then (G.N2 u ∩ G.N1 v) else ∅

/-- Arcs u→c and v→c for each interior neighbour c of the pair (u,v). No guards. -/
def interiorArcs (u v : α) : Finset (α × α) :=
  (G.interiorNbrs u v).image (fun c => (u, c)) ∪
  (G.interiorNbrs u v).image (fun c => (v, c))

/-- Walk of exactly `n` edges from `u` to `v`, extended at the end (matches BFS). -/
inductive PathLen : α → α → Nat → Prop
  | refl (u : α) : PathLen u u 0
  | tail {u v w : α} {n : Nat} : PathLen u v n → G.Adj v w → PathLen u w (n + 1)

/-- The shortest path length is the least `n` for which a path exists. -/
def ShortestPathLen (u v : α) (n : Nat) : Prop :=
  PathLen G u v n ∧ ∀ m, PathLen G u v m → n ≤ m

/-- Remove the arc x → c. Same vertices, so `edge_valid` is inherited. -/
def removeArc (x c : α) : FiniteGraph α where
  vertices := G.vertices
  edges := G.edges.erase (x, c)
  edge_valid := fun e he => G.edge_valid e (Finset.mem_of_mem_erase he)

end Nbrs

section NbrLemmas
variable {α : Type} [DecidableEq α] {G : FiniteGraph α}

lemma ShortestPathLen.unique {u v : α} {n m : Nat}
    (h₁ : G.ShortestPathLen u v n) (h₂ : G.ShortestPathLen u v m) : n = m :=
  le_antisymm (h₁.2 m h₂.1) (h₂.2 n h₁.1)

lemma mem_interiorNbrs {u v w : α} :
    w ∈ G.interiorNbrs u v ↔ G.Adj u v ∧ G.Adj u w ∧ G.Adj v w := by
  unfold interiorNbrs
  split_ifs with h <;> simp [h]

lemma mem_exteriorNbrs {u v w : α} :
    w ∈ G.exteriorNbrs u v ↔
      G.Adj u v ∧ (((∃ x, G.Adj u x ∧ G.Adj x w) ∧ w ≠ u ∧ ¬ G.Adj u w) ∧ G.Adj v w) := by
  unfold exteriorNbrs
  split_ifs with h
  · simp [h, mem_N2]
  · simp [h]

lemma interiorNbrs_subset_N1 (u v : α) : G.interiorNbrs u v ⊆ G.N1 u := by
  unfold interiorNbrs
  split_ifs
  · exact Finset.inter_subset_left
  · exact Finset.empty_subset _

lemma exteriorNbrs_subset_N2 (u v : α) : G.exteriorNbrs u v ⊆ G.N2 u := by
  unfold exteriorNbrs
  split_ifs
  · exact Finset.inter_subset_left
  · exact Finset.empty_subset _

lemma interior_exterior_disjoint (u v : α) :
    Disjoint (G.interiorNbrs u v) (G.exteriorNbrs u v) :=
  (disjoint_N1_N2 u).mono (interiorNbrs_subset_N1 u v) (exteriorNbrs_subset_N2 u v)

theorem interior_neighbors_implies_first_neighbors {u v c : α}
    (h : c ∈ G.interiorNbrs u v) : c ∈ G.N1 u ∧ c ∈ G.N1 v :=
  ⟨mem_N1.2 (mem_interiorNbrs.1 h).2.1, mem_N1.2 (mem_interiorNbrs.1 h).2.2⟩

/-- Needs the arc `u → v`: otherwise `exteriorNbrs u v = ∅`. -/
theorem mem_exteriorNbrs_iff {u v c : α} (h : G.Adj u v) :
    c ∈ G.exteriorNbrs u v ↔ c ∈ G.N2 u ∧ c ∈ G.N1 v := by
  unfold exteriorNbrs
  rw [if_pos h]
  exact Finset.mem_inter

lemma interiorArcs_adj {u v a b : α} (h : (a, b) ∈ G.interiorArcs u v) :
    G.Adj a b := by
  simp only [interiorArcs, Finset.mem_union, Finset.mem_image] at h
  rcases h with ⟨c, hc, he⟩ | ⟨c, hc, he⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact (mem_interiorNbrs.1 hc).2.1      -- Adj u c
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact (mem_interiorNbrs.1 hc).2.2      -- Adj v c

lemma adj_removeArc {x c u v : α} :
    (G.removeArc x c).Adj u v ↔ (u, v) ≠ (x, c) ∧ G.Adj u v := by
  simp [removeArc, Adj, Finset.mem_erase]

/-- HTML Lemma 3.12: if an arc `u → v` has `|ext(u,v)| ≥ d⁺(u)`, then `u` is Seymour. -/
theorem seymour_of_ext_card_ge {u v : α}
    (h : G.cardN1 u ≤ (G.exteriorNbrs u v).card) : G.IsSeymour u := by
  unfold IsSeymour cardN2
  exact h.trans (Finset.card_le_card (exteriorNbrs_subset_N2 u v))

/-- HTML Thm 3.1(1): for an arc `u → v` of an oriented graph, `N⁺(v) = int(u,v) ⊔ ext(u,v)`. -/
theorem N1_eq_int_union_ext (hO : G.IsOriented) {u v : α} (huv : G.Adj u v) :
    G.N1 v = G.interiorNbrs u v ∪ G.exteriorNbrs u v := by
  ext w
  constructor
  · intro hw
    have hvw : G.Adj v w := mem_N1.1 hw
    have hirr : ¬ G.Adj v v := hO.1 v huv.mem_vertices.2
    have hwu : w ≠ u := by
      intro h
      have hvu : G.Adj v u := h ▸ hvw
      have huv' : u = v := hO.2 u v huv hvu
      exact hirr (huv' ▸ hvu)
    by_cases hwu' : G.Adj u w
    · exact Finset.mem_union_left _ (mem_interiorNbrs.2 ⟨huv, hwu', hvw⟩)
    · exact Finset.mem_union_right _
        (mem_exteriorNbrs.2 ⟨huv, ⟨⟨⟨v, huv, hvw⟩, hwu, hwu'⟩, hvw⟩⟩)
  · intro hw
    rcases Finset.mem_union.1 hw with h | h
    · exact mem_N1.2 (mem_interiorNbrs.1 h).2.2
    · exact mem_N1.2 (mem_exteriorNbrs.1 h).2.2

theorem card_N1_eq_int_add_ext (hO : G.IsOriented) {u v : α} (huv : G.Adj u v) :
    (G.N1 v).card = (G.interiorNbrs u v).card + (G.exteriorNbrs u v).card := by
  rw [N1_eq_int_union_ext hO huv]
  exact card_union_disj (interior_exterior_disjoint u v)

/-- HTML Thm 3.1(2), first half: `N⁺⁺(u) = ⋃_{v ∈ N⁺(u)} ext(u,v)`. -/
theorem N2_eq_biUnion_ext (u : α) :
    G.N2 u = (G.N1 u).biUnion (fun v' => G.exteriorNbrs u v') := by
  ext z
  constructor
  · intro hz
    obtain ⟨⟨v', hv'1, hv'2⟩, hzu, hzn⟩ := mem_N2.1 hz
    exact Finset.mem_biUnion.2 ⟨v', mem_N1.2 hv'1,
      mem_exteriorNbrs.2 ⟨hv'1, ⟨⟨⟨v', hv'1, hv'2⟩, hzu, hzn⟩, hv'2⟩⟩⟩
  · intro hz
    obtain ⟨v', -, hv'⟩ := Finset.mem_biUnion.1 hz
    exact exteriorNbrs_subset_N2 u v' hv'

/-- HTML Thm 3.1(2), degree form: if `u` is non-Seymour and `u → v`, then
`d⁺(v) + 1 ≤ |int(u,v)| + d⁺(u)`. -/
theorem int_card_ge_of_nonSeymour (hO : G.IsOriented) {u v : α} (huv : G.Adj u v)
    (hu : G.cardN2 u < G.cardN1 u) :
    G.cardN1 v + 1 ≤ (G.interiorNbrs u v).card + G.cardN1 u := by
  have h1 : G.cardN1 v = (G.interiorNbrs u v).card + (G.exteriorNbrs u v).card :=
    card_N1_eq_int_add_ext hO huv
  have h2 : (G.exteriorNbrs u v).card ≤ G.cardN2 u :=
    Finset.card_le_card (exteriorNbrs_subset_N2 u v)
  omega

/-- Formal core of the last step of HTML Thm 4.2: if `a → b`, `N⁺(b) ∩ N⁺(a) = ∅`
and `d⁺(a) ≤ d⁺(b)`, then `a` is Seymour (all of `N⁺(b)` lies in `N⁺⁺(a)`). -/
theorem seymour_of_disjoint_out (hO : G.IsOriented) {a b : α} (hab : G.Adj a b)
    (hdisj : ∀ w, G.Adj b w → ¬ G.Adj a w) (hdeg : G.cardN1 a ≤ G.cardN1 b) :
    G.IsSeymour a := by
  have hsub : G.N1 b ⊆ G.N2 a := by
    intro w hw
    have hbw : G.Adj b w := mem_N1.1 hw
    have hwa : w ≠ a := by
      intro h
      have hba : G.Adj b a := h ▸ hbw
      have hab' : a = b := hO.2 a b hab hba
      exact hO.1 b hab.mem_vertices.2 (hab' ▸ hba)
    exact mem_N2.2 ⟨⟨b, hab, hbw⟩, hwa, hdisj w hbw⟩
  unfold IsSeymour cardN2
  exact hdeg.trans (Finset.card_le_card hsub)

/-- HTML Lemma 3.5 (inequality half): `|N⁺⁺(u)| ≤ Σ_{w ∈ N⁺(u)} (|N⁺(w)| − |A_u(w)|)`
where `A_u(w) = N⁺(w) ∩ B₁(u)`.  The exact identity with the overlap term `Ov₂`
is `cardN2_add_ov2_eq_sum` below. -/
theorem N2_card_le_sum (u : α) :
    (G.N2 u).card ≤
      (G.N1 u).sum (fun w => (G.N1 w).card - (G.N1 w ∩ G.B1 u).card) := by
  have hsub : G.N2 u ⊆ (G.N1 u).biUnion (fun w => G.N1 w \ G.B1 u) := by
    intro z hz
    rw [N2_eq_sdiff] at hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.1 hz
    obtain ⟨w, hw, hzw⟩ := Finset.mem_biUnion.1 hz1
    exact Finset.mem_biUnion.2 ⟨w, hw, Finset.mem_sdiff.2 ⟨hzw, hz2⟩⟩
  calc (G.N2 u).card
      ≤ ((G.N1 u).biUnion (fun w => G.N1 w \ G.B1 u)).card := Finset.card_le_card hsub
    _ ≤ (G.N1 u).sum (fun w => (G.N1 w \ G.B1 u).card) := Finset.card_biUnion_le
    _ = (G.N1 u).sum (fun w => (G.N1 w).card - (G.N1 w ∩ G.B1 u).card) := by
        apply Finset.sum_congr rfl
        intro w _
        have key : (G.N1 w \ G.B1 u).card + (G.N1 w ∩ G.B1 u).card = (G.N1 w).card := by
          first
            | exact Finset.card_sdiff_add_card_inter _ _
            | (rw [← card_union_disj (Finset.disjoint_sdiff_inter _ _),
                Finset.sdiff_union_inter])
        omega

end NbrLemmas

/-! ## Counting helpers (induced arcs) -/

section ParentTriangles
variable {α : Type} [DecidableEq α] {G : FiniteGraph α}

/-- Induced out-neighbors of `a` inside a subset `W`. -/
def inducedNbrs (G : FiniteGraph α) (W : Finset α) (a : α) : Finset α :=
  G.N1 a ∩ W

/-- Induced arcs inside `W`, realized as pairs `(a, b)` with `a ∈ W` and `b ∈ G.N1 a ∩ W`. -/
def inducedArcs (G : FiniteGraph α) (W : Finset α) : Finset (α × α) :=
  W.biUnion fun a => (G.inducedNbrs W a).image fun b => (a, b)

/-- Part (1): `|A(G[W])| = ∑_{a ∈ W} d⁺_{G[W]}(a)`. -/
lemma card_inducedArcs_eq_sum (W : Finset α) :
    (G.inducedArcs W).card = ∑ a ∈ W, (G.inducedNbrs W a).card := by
  unfold inducedArcs
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a _ => ?_
    exact Finset.card_image_of_injective _ (fun b₁ b₂ h => (Prod.mk.inj h).2)
  · intro a _ a' _ haa'
    refine Finset.disjoint_left.2 ?_
    intro p hp hp'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨b', _, h'⟩ := Finset.mem_image.1 hp'
    exact haa' (Prod.mk.inj h').1.symm

/-- Part (3a): if every `a ∈ W` has value `≥ r`, the sum over `W` is `≥ |W| * r`. -/
lemma sum_ge_mul_of_lower_bound {W : Finset α} (f : α → Nat) (r : Nat)
    (h : ∀ a ∈ W, r ≤ f a) :
    W.card * r ≤ ∑ a ∈ W, f a := by
  calc W.card * r = ∑ _a ∈ W, r := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ a ∈ W, f a := Finset.sum_le_sum h

/-- Part (3b) / Extremality (1): if every `a ∈ W` has value `≥ r` and some `v' ∈ W`
    has value `≥ r + 1`, then the sum over `W` is `≥ |W| * r + 1`. -/
lemma sum_ge_mul_add_one_of_strict {W : Finset α} (f : α → Nat) (r : Nat)
    (h : ∀ a ∈ W, r ≤ f a) {v' : α} (hv' : v' ∈ W) (hstrict : r + 1 ≤ f v') :
    W.card * r + 1 ≤ ∑ a ∈ W, f a := by
  have hsplit : ∑ a ∈ W, f a = f v' + ∑ a ∈ W.erase v', f a := by
    rw [← Finset.add_sum_erase W f hv']
  have hrest : (W.erase v').card * r ≤ ∑ a ∈ W.erase v', f a := by
    calc (W.erase v').card * r = ∑ _a ∈ W.erase v', r := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ a ∈ W.erase v', f a :=
          Finset.sum_le_sum fun a ha => h a (Finset.mem_of_mem_erase ha)
  have hcard : W.card = (W.erase v').card + 1 :=
    (Finset.card_erase_add_one hv').symm
  have hexp : W.card * r = (W.erase v').card * r + r := by
    rw [hcard, Nat.add_mul, Nat.one_mul]
  omega

end ParentTriangles

/-! ## 3. BFS from an explicit root `s` (raw machinery) -/

section Defs2
variable {α : Type} [DecidableEq α] (G : FiniteGraph α)

def bfsState (s : α) : Nat → Finset α × Finset α
  | 0 => (∅, ({s} : Finset α).filter (· ∈ G.vertices))
  | n + 1 =>
    let st := bfsState s n
    (st.1 ∪ st.2, (st.2.biUnion G.N1) \ (st.1 ∪ st.2))

def layer (s : α) (n : Nat) : Finset α := (G.bfsState s n).2
def seen  (s : α) (n : Nat) : Finset α := (G.bfsState s n).1

/-- No back arcs *at layer `k`*: no vertex of layer `k` has an out-neighbour in an
earlier layer (HTML Def 2.6, one layer at a time). -/
def NoBackAt (s : α) (k : Nat) : Prop :=
  ∀ x ∈ G.layer s k, G.N1 x ∩ G.seen s k = ∅

end Defs2

section Lemmas2
variable {α : Type} [DecidableEq α] {G : FiniteGraph α}

@[simp] lemma layer_zero (s : α) :
    G.layer s 0 = ({s} : Finset α).filter (· ∈ G.vertices) := rfl
@[simp] lemma seen_zero (s : α) : G.seen s 0 = ∅ := rfl
lemma seen_succ (s : α) (n : Nat) : G.seen s (n+1) = G.seen s n ∪ G.layer s n := rfl
lemma layer_succ (s : α) (n : Nat) :
    G.layer s (n+1) = ((G.layer s n).biUnion G.N1) \ (G.seen s n ∪ G.layer s n) := rfl

/-- Layer 0 is the root, when the root is a vertex. -/
lemma layer_zero_of_mem {s : α} (hs : s ∈ G.vertices) : G.layer s 0 = {s} := by
  rw [layer_zero]
  ext x
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · rintro rfl
    exact ⟨rfl, hs⟩

/-- Layer 1 is the out-neighborhood of the root minus the root itself. -/
lemma layer_one_eq {s : α} (hs : s ∈ G.vertices) : G.layer s 1 = G.N1 s \ {s} := by
  show G.layer s (0 + 1) = G.N1 s \ {s}
  rw [layer_succ, layer_zero_of_mem hs, seen_zero, Finset.singleton_biUnion,
    Finset.empty_union]

lemma disjoint_layer_seen (s : α) (n : Nat) : Disjoint (G.layer s n) (G.seen s n) := by
  cases n with
  | zero => simp
  | succ n => rw [layer_succ, seen_succ]; exact Finset.sdiff_disjoint

lemma layer_subset_seen {s : α} {m n : Nat} (h : m < n) : G.layer s m ⊆ G.seen s n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [seen_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact (ih h).trans Finset.subset_union_left
    · exact Finset.subset_union_right

lemma disjoint_layers {s : α} {m n : Nat} (h : m < n) :
    Disjoint (G.layer s m) (G.layer s n) :=
  ((disjoint_layer_seen s n).mono_right (layer_subset_seen h)).symm

lemma layer_subset_vertices (s : α) (n : Nat) : G.layer s n ⊆ G.vertices := by
  cases n with
  | zero => intro v hv; exact (Finset.mem_filter.1 hv).2
  | succ n =>
    intro v hv
    rw [layer_succ] at hv
    obtain ⟨hv, -⟩ := Finset.mem_sdiff.1 hv
    obtain ⟨u, -, hu⟩ := Finset.mem_biUnion.1 hv
    exact N1_subset_vertices hu

lemma layer_succ_eq_empty {s : α} {n : Nat} (h : G.layer s n = ∅) :
    G.layer s (n+1) = ∅ := by
  rw [layer_succ, h]; simp

end Lemmas2

section Lemmas2b
variable {α : Type} [DecidableEq α] {G : FiniteGraph α} {s : α} {k : Nat}

lemma seen_subset_seen_succ (s : α) (k : Nat) : G.seen s k ⊆ G.seen s (k + 1) := by
  rw [seen_succ]; exact Finset.subset_union_left

/-- HTML Remark 2.1 (forward layer containment): an arc leaving layer `k` lands in a
layer `≤ k` (`seen (k+1)`) or in layer `k+1`. -/
lemma adj_mem_seen_or_layer_succ {x y : α} (hx : x ∈ G.layer s k) (h : G.Adj x y) :
    y ∈ G.seen s (k + 1) ∨ y ∈ G.layer s (k + 1) := by
  by_cases hy : y ∈ G.seen s (k + 1)
  · exact Or.inl hy
  · refine Or.inr ?_
    rw [layer_succ]
    refine Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨x, hx, mem_N1.2 h⟩, ?_⟩
    rwa [seen_succ] at hy

/-- HTML Lemma 3.2: `R_{k+1} ⊆ ⋃_{u ∈ R_k} N⁺(u)`. -/
lemma layer_succ_subset_biUnion (s : α) (k : Nat) :
    G.layer s (k + 1) ⊆ (G.layer s k).biUnion G.N1 := by
  intro x hx
  rw [layer_succ] at hx
  exact (Finset.mem_sdiff.1 hx).1

lemma N1_subset_layers (hk : G.NoBackAt s k) {x : α} (hx : x ∈ G.layer s k) :
    G.N1 x ⊆ G.layer s k ∪ G.layer s (k + 1) := by
  intro w hw
  rcases adj_mem_seen_or_layer_succ hx (mem_N1.1 hw) with hy | hy
  · rw [seen_succ] at hy
    rcases Finset.mem_union.1 hy with hy | hy
    · exfalso
      have hmem : w ∈ G.N1 x ∩ G.seen s k := Finset.mem_inter.2 ⟨hw, hy⟩
      rw [hk x hx] at hmem
      simp at hmem
    · exact Finset.mem_union_left _ hy
  · exact Finset.mem_union_right _ hy

lemma N2_subset_layers (hk : G.NoBackAt s k) (hk1 : G.NoBackAt s (k + 1))
    {u : α} (hu : u ∈ G.layer s k) :
    G.N2 u ⊆ G.layer s k ∪ (G.layer s (k + 1) ∪ G.layer s (k + 2)) := by
  intro z hz
  obtain ⟨⟨w, huw, hwz⟩, -, -⟩ := mem_N2.1 hz
  have hw : w ∈ G.layer s k ∪ G.layer s (k + 1) := N1_subset_layers hk hu (mem_N1.2 huw)
  rcases Finset.mem_union.1 hw with hw | hw
  · have h2 := N1_subset_layers hk hw (mem_N1.2 hwz)
    rcases Finset.mem_union.1 h2 with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
  · have h2 := N1_subset_layers hk1 hw (mem_N1.2 hwz)
    rcases Finset.mem_union.1 h2 with h | h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)

/-- HTML Lemma 2.2 (splitting the Seymour condition). -/
theorem seymour_of_split (hk : G.NoBackAt s k) (hk1 : G.NoBackAt s (k + 1))
    {u : α} (hu : u ∈ G.layer s k)
    (hint : (G.N1 u ∩ G.layer s k).card ≤ (G.N2 u ∩ G.layer s k).card)
    (hfwd : (G.N1 u ∩ G.layer s (k + 1)).card ≤
      (G.N2 u ∩ (G.layer s (k + 1) ∪ G.layer s (k + 2))).card) :
    G.IsSeymour u := by
  have hdisj : Disjoint (G.layer s k) (G.layer s (k + 1) ∪ G.layer s (k + 2)) :=
    Finset.disjoint_union_right.2
      ⟨disjoint_layers (by omega : k < k + 1), disjoint_layers (by omega : k < k + 2)⟩
  have hN1 : (G.N1 u).card =
      (G.N1 u ∩ G.layer s k).card + (G.N1 u ∩ G.layer s (k + 1)).card :=
    card_eq_inter_add_inter (N1_subset_layers hk hu) (disjoint_layers (by omega : k < k + 1))
  have hN2 : (G.N2 u).card = (G.N2 u ∩ G.layer s k).card +
      (G.N2 u ∩ (G.layer s (k + 1) ∪ G.layer s (k + 2))).card :=
    card_eq_inter_add_inter (N2_subset_layers hk hk1 hu) hdisj
  unfold IsSeymour cardN1 cardN2
  omega

/-- HTML Lemma 4.1 (out-degree conservation): forward + intra-layer + back. -/
theorem out_degree_conservation {x : α} (hx : x ∈ G.layer s k) :
    (G.N1 x).card = (G.N1 x ∩ G.layer s (k + 1)).card + (G.N1 x ∩ G.layer s k).card
      + (G.N1 x ∩ G.seen s k).card := by
  have hL1S : Disjoint (G.layer s (k + 1)) (G.seen s k) :=
    (disjoint_layer_seen s (k + 1)).mono_right (seen_subset_seen_succ s k)
  have hL0S : Disjoint (G.layer s k) (G.seen s k) := disjoint_layer_seen s k
  have hL10 : Disjoint (G.layer s (k + 1)) (G.layer s k) :=
    (disjoint_layers (by omega : k < k + 1)).symm
  have hdisj1 : Disjoint (G.N1 x ∩ G.layer s (k + 1)) (G.N1 x ∩ G.layer s k) :=
    hL10.mono Finset.inter_subset_right Finset.inter_subset_right
  have hdisj2 : Disjoint ((G.N1 x ∩ G.layer s (k + 1)) ∪ (G.N1 x ∩ G.layer s k))
      (G.N1 x ∩ G.seen s k) :=
    Finset.disjoint_union_left.2
      ⟨hL1S.mono Finset.inter_subset_right Finset.inter_subset_right,
       hL0S.mono Finset.inter_subset_right Finset.inter_subset_right⟩
  have hset : G.N1 x = ((G.N1 x ∩ G.layer s (k + 1)) ∪ (G.N1 x ∩ G.layer s k))
      ∪ (G.N1 x ∩ G.seen s k) := by
    ext w
    constructor
    · intro hw
      rcases adj_mem_seen_or_layer_succ hx (mem_N1.1 hw) with hy | hy
      · rw [seen_succ] at hy
        rcases Finset.mem_union.1 hy with hy | hy
        · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hw, hy⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hw, hy⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hw, hy⟩))
    · intro hw
      rcases Finset.mem_union.1 hw with h | h
      · rcases Finset.mem_union.1 h with h | h
        · exact (Finset.mem_inter.1 h).1
        · exact (Finset.mem_inter.1 h).1
      · exact (Finset.mem_inter.1 h).1
  calc (G.N1 x).card
      = (((G.N1 x ∩ G.layer s (k + 1)) ∪ (G.N1 x ∩ G.layer s k))
          ∪ (G.N1 x ∩ G.seen s k)).card := congrArg Finset.card hset
    _ = ((G.N1 x ∩ G.layer s (k + 1)) ∪ (G.N1 x ∩ G.layer s k)).card
          + (G.N1 x ∩ G.seen s k).card := card_union_disj hdisj2
    _ = (G.N1 x ∩ G.layer s (k + 1)).card + (G.N1 x ∩ G.layer s k).card
          + (G.N1 x ∩ G.seen s k).card := by rw [card_union_disj hdisj1]

/-- HTML Lemma 4.1, trade-off form: each back arc costs one unit of
interior-plus-forward out-degree. -/
theorem back_arc_tradeoff {x : α} (hx : x ∈ G.layer s k) :
    (G.N1 x ∩ G.layer s k).card + (G.N1 x ∩ G.layer s (k + 1)).card =
      (G.N1 x).card - (G.N1 x ∩ G.seen s k).card := by
  have := out_degree_conservation (G := G) (s := s) (k := k) hx
  omega

/-- Degree part of HTML Thm 3.4: with no back arcs at `x`, intra-layer degree `k-1`
and forward degree `δ-(k-1)`, the out-degree is exactly `δ`. -/
theorem degree_eq_of_layer_profile {x : α} (hx : x ∈ G.layer s k)
    (hnb : G.N1 x ∩ G.seen s k = ∅) (δ : Nat) (hkδ : k - 1 ≤ δ)
    (hint : (G.N1 x ∩ G.layer s k).card = k - 1)
    (hfwd : (G.N1 x ∩ G.layer s (k + 1)).card = δ - (k - 1)) :
    (G.N1 x).card = δ := by
  have h := out_degree_conservation (G := G) (s := s) (k := k) hx
  have h0 : (G.N1 x ∩ G.seen s k).card = 0 := by
    rw [hnb, Finset.card_empty]
  omega

lemma not_mem_far_layers {j : Nat} (hjk : j + 1 < k) {w : α}
    (hw : w ∈ G.layer s k ∨ w ∈ G.layer s (k + 1)) :
    w ∉ G.layer s j ∧ w ∉ G.layer s (j + 1) := by
  rcases hw with hw | hw
  · exact ⟨fun hj => (Finset.disjoint_left.1 (disjoint_layers (by omega : j < k)) hj) hw,
      fun hj => (Finset.disjoint_left.1 (disjoint_layers (by omega : j + 1 < k)) hj) hw⟩
  · exact ⟨fun hj => (Finset.disjoint_left.1 (disjoint_layers (by omega : j < k + 1)) hj) hw,
      fun hj => (Finset.disjoint_left.1 (disjoint_layers (by omega : j + 1 < k + 1)) hj) hw⟩

/-- Disjoint children: if `y ∈ R_j` has no back arcs and `x`'s out-neighbours avoid
`R_j ∪ R_{j+1}`, then `N⁺(y) ∩ N⁺(x) = ∅`. -/
lemma disjoint_out_of_far_layers {j : Nat} (hj : G.NoBackAt s j) {x y : α}
    (hy : y ∈ G.layer s j)
    (hxo : ∀ w, G.Adj x w → w ∉ G.layer s j ∧ w ∉ G.layer s (j + 1)) :
    ∀ w, G.Adj y w → ¬ G.Adj x w := by
  intro w hyw hxw
  rcases Finset.mem_union.1 (N1_subset_layers hj hy (mem_N1.2 hyw)) with h | h
  · exact (hxo w hxw).1 h
  · exact (hxo w hxw).2 h

end Lemmas2b
structure ArcGraph (α : Type*) [DecidableEq α] where
  edges : Finset (α × α)

namespace ArcGraph

variable {α : Type*} [DecidableEq α]

def outArcs (E : Finset (α × α)) (v : α) : Finset (α × α) :=
  E.filter fun e => e.1 = v

def inArcs (E : Finset (α × α)) (v : α) : Finset (α × α) :=
  E.filter fun e => e.2 = v

def IsBalancedAt (E : Finset (α × α)) (v : α) : Prop :=
  (outArcs E v).card = (inArcs E v).card

def IsBalanced (E : Finset (α × α)) : Prop :=
  ∀ v, IsBalancedAt E v

/-- Removing a balanced arc set `C ⊆ E` preserves balance at every vertex `v`. -/
lemma isBalancedAt_sdiff {E C : Finset (α × α)} {v : α} (hCE : C ⊆ E)
    (hE : IsBalancedAt E v) (hC : IsBalancedAt C v) :
    IsBalancedAt (E \ C) v := by
  have hout_part : (outArcs (E \ C) v).card + (outArcs C v).card = (outArcs E v).card := by
    have hunion : outArcs (E \ C) v ∪ outArcs C v = outArcs E v := by
      ext e
      simp only [outArcs, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro (⟨⟨heE, _⟩, hev⟩ | ⟨heC, hev⟩)
        · exact ⟨heE, hev⟩
        · exact ⟨hCE heC, hev⟩
      · rintro ⟨heE, hev⟩
        by_cases heC : e ∈ C
        · exact Or.inr ⟨heC, hev⟩
        · exact Or.inl ⟨⟨heE, heC⟩, hev⟩
    have hdisj : Disjoint (outArcs (E \ C) v) (outArcs C v) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [outArcs, Finset.mem_filter, Finset.mem_sdiff] at h1 h2
      exact h1.1.2 h2.1
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hin_part : (inArcs (E \ C) v).card + (inArcs C v).card = (inArcs E v).card := by
    have hunion : inArcs (E \ C) v ∪ inArcs C v = inArcs E v := by
      ext e
      simp only [inArcs, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro (⟨⟨heE, _⟩, hev⟩ | ⟨heC, hev⟩)
        · exact ⟨heE, hev⟩
        · exact ⟨hCE heC, hev⟩
      · rintro ⟨heE, hev⟩
        by_cases heC : e ∈ C
        · exact Or.inr ⟨heC, hev⟩
        · exact Or.inl ⟨⟨heE, heC⟩, hev⟩
    have hdisj : Disjoint (inArcs (E \ C) v) (inArcs C v) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [inArcs, Finset.mem_filter, Finset.mem_sdiff] at h1 h2
      exact h1.1.2 h2.1
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  unfold IsBalancedAt at hE hC ⊢
  omega

/-- Well-founded peeling: if from every nonempty `E` with `P E` we can extract a nonempty
balanced `C ⊆ E` with `P (E \ C)`, then `E` decomposes into pairwise arc-disjoint nonempty
balanced pieces whose union is `E`. -/
theorem peel_disjoint_cycles
    (P : Finset (α × α) → Prop)
    (step : ∀ E, E.Nonempty → P E →
      ∃ C ⊆ E, C.Nonempty ∧ IsBalanced C ∧ P (E \ C)) :
    ∀ (n : Nat) (E : Finset (α × α)), E.card ≤ n → P E →
      ∃ cs : List (Finset (α × α)),
        cs.Pairwise Disjoint ∧
        (∀ C ∈ cs, C ⊆ E ∧ C.Nonempty ∧ IsBalanced C) ∧
        cs.foldr (· ∪ ·) ∅ = E := by
  intro n
  induction n with
  | zero =>
    intro E hcard _
    have hE : E = ∅ := Finset.card_eq_zero.1 (by omega)
    subst hE
    exact ⟨[], List.Pairwise.nil, by simp, by simp⟩
  | succ n ih =>
    intro E hcard hP
    by_cases hne : E.Nonempty
    · obtain ⟨C, hCE, hCne, hCbal, hP'⟩ := step E hne hP
      have hlt : (E \ C).card < E.card :=
        Finset.card_lt_card (Finset.sdiff_ssubset hCE hCne)
      obtain ⟨cs, hpw, hmem, hunion⟩ := ih (E \ C) (by omega) hP'
      refine ⟨C :: cs, ?_, ?_, ?_⟩
      · refine List.pairwise_cons.2 ⟨fun D hD => ?_, hpw⟩
        exact Finset.disjoint_of_subset_right (hmem D hD).1 Finset.disjoint_sdiff
      · intro D hD
        rcases List.mem_cons.1 hD with rfl | hD
        · exact ⟨hCE, hCne, hCbal⟩
        · obtain ⟨h1, h2, h3⟩ := hmem D hD
          exact ⟨h1.trans Finset.sdiff_subset, h2, h3⟩
      · simp only [List.foldr_cons]
        rw [hunion]
        exact Finset.union_sdiff_of_subset hCE
    · have hE : E = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      subst hE
      exact ⟨[], List.Pairwise.nil, by simp, by simp⟩

end ArcGraph



/-! ## Circulant tournaments `Cay(ℤ_m, {1,…,s})` -/

/-- (added) Cyclic distance from `x` forward to `y` in `ℤ_m`. -/
def cdist (m x y : Nat) : Nat := if x ≤ y then y - x else y + m - x

/-- (added) The circulant digraph on `{0,…,m-1}` with arcs `x → x + d (mod m)`, `1 ≤ d ≤ s`. -/
def circulant (m s : Nat) : FiniteGraph Nat where
  vertices := Finset.range m
  edges := ((Finset.range m) ×ˢ (Finset.Icc 1 s)).image fun p => (p.1, (p.1 + p.2) % m)
  edge_valid := by
    intro e he
    obtain ⟨⟨a, j⟩, hp, rfl⟩ := Finset.mem_image.1 he
    have ha : a < m := Finset.mem_range.1 (Finset.mem_product.1 hp).1
    exact ⟨Finset.mem_range.2 ha, Finset.mem_range.2 (Nat.mod_lt _ (by omega))⟩

lemma circ_mod_add {m x j : Nat} (hx : x < m) (hj : j < m) :
    (x + j) % m = if x + j < m then x + j else x + j - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

/-- Stepping `j` from `x` lands at distance `j`. -/
lemma circ_cdist_add {m x j : Nat} (hx : x < m) (hj : j < m) :
    cdist m x ((x + j) % m) = j := by
  rw [circ_mod_add hx hj]
  unfold cdist
  split_ifs <;> omega

/-- Every `y < m` is reached from `x` by stepping `cdist m x y`. -/
lemma circ_add_cdist {m x y : Nat} (hx : x < m) (hy : y < m) :
    (x + cdist m x y) % m = y := by
  unfold cdist
  split_ifs with h
  · have e : x + (y - x) = y := by omega
    rw [e]; exact Nat.mod_eq_of_lt hy
  · have e : x + (y + m - x) = y + m := by omega
    rw [e, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hy

lemma circ_cdist_eq_zero {m x y : Nat} (h : cdist m x y = 0) (hx : x < m) (hy : y < m) :
    x = y := by
  simp only [cdist] at h
  split_ifs at h <;> omega

/-! ### Adjacency, orientation -/

lemma circ_adj {m s x y : Nat} (hs : s < m) :
    (circulant m s).Adj x y ↔ x < m ∧ y < m ∧ 1 ≤ cdist m x y ∧ cdist m x y ≤ s := by
  constructor
  · intro h
    obtain ⟨⟨a, j⟩, hp, hq⟩ := Finset.mem_image.1 (show (x, y) ∈ (circulant m s).edges from h)
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    have ha : a < m := Finset.mem_range.1 hp1
    have hj : 1 ≤ j ∧ j ≤ s := Finset.mem_Icc.1 hp2
    have hq' : (a, (a + j) % m) = (x, y) := hq
    obtain ⟨hax, hay⟩ := Prod.mk.inj hq'
    subst hax; subst hay
    have hd := circ_cdist_add (m := m) (x := a) (j := j) ha (by omega)
    exact ⟨ha, Nat.mod_lt _ (by omega), by omega, by omega⟩
  · rintro ⟨hx, hy, h1, h2⟩
    have hmem : (x, y) ∈ (circulant m s).edges := by
      refine Finset.mem_image.2 ⟨(x, cdist m x y), ?_, ?_⟩
      · exact Finset.mem_product.2 ⟨Finset.mem_range.2 hx, Finset.mem_Icc.2 ⟨h1, h2⟩⟩
      · show (x, (x + cdist m x y) % m) = (x, y)
        rw [circ_add_cdist hx hy]
    exact hmem

lemma circ_oriented {m s : Nat} (hs : 2 * s + 1 ≤ m) : (circulant m s).IsOriented := by
  have hsm : s < m := by omega
  refine ⟨?_, ?_⟩
  · intro u _ hadj
    obtain ⟨_, _, h1, _⟩ := (circ_adj hsm).1 hadj
    have h0 : cdist m u u = 0 := by simp [cdist]
    omega
  · intro u v huv hvu
    obtain ⟨_, _, a1, a2⟩ := (circ_adj hsm).1 huv
    obtain ⟨_, _, b1, b2⟩ := (circ_adj hsm).1 hvu
    simp only [cdist] at a1 a2 b1 b2
    split_ifs at a1 a2 b1 b2 <;> omega

/-! ### First neighbourhood -/

lemma circ_N1 {m s x : Nat} (hs : 2 * s + 1 ≤ m) (hx : x < m) :
    (circulant m s).N1 x = (Finset.Icc 1 s).image (fun j => (x + j) % m) := by
  have hsm : s < m := by omega
  ext y
  rw [mem_N1, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨_, hy, h1, h2⟩ := (circ_adj hsm).1 h
    exact ⟨cdist m x y, Finset.mem_Icc.2 ⟨h1, h2⟩, circ_add_cdist hx hy⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
    have hd := circ_cdist_add (m := m) hx (by omega : j < m)
    exact (circ_adj hsm).2 ⟨hx, Nat.mod_lt _ (by omega), by omega, by omega⟩

lemma circ_cardN1 {m s x : Nat} (hs : 2 * s + 1 ≤ m) (hx : x < m) :
    (circulant m s).cardN1 x = s := by
  have hinj : Set.InjOn (fun j => (x + j) % m) (↑(Finset.Icc 1 s) : Set Nat) := by
    intro a ha b hb hab
    have ha' : 1 ≤ a ∧ a ≤ s := Finset.mem_Icc.1 ha
    have hb' : 1 ≤ b ∧ b ≤ s := Finset.mem_Icc.1 hb
    have hab' : (x + a) % m = (x + b) % m := hab
    have h := congrArg (cdist m x) hab'
    rw [circ_cdist_add (j := a) hx (by omega), circ_cdist_add (j := b) hx (by omega)] at h
    exact h
  unfold cardN1
  rw [circ_N1 hs hx, Finset.card_image_of_injOn hinj]
  simp

/-! ### Second neighbourhood -/

lemma circ_mem_N2 {m s x y : Nat} (hs : 2 * s + 1 ≤ m) (hx : x < m) :
    y ∈ (circulant m s).N2 x ↔ y < m ∧ s + 1 ≤ cdist m x y ∧ cdist m x y ≤ 2 * s := by
  have hsm : s < m := by omega
  rw [mem_N2 (G := circulant m s)]
  constructor
  · rintro ⟨⟨z, hxz, hzy⟩, hyx, hnadj⟩
    obtain ⟨_, hz, a1, a2⟩ := (circ_adj hsm).1 hxz
    obtain ⟨_, hy, b1, b2⟩ := (circ_adj hsm).1 hzy
    have hn : ¬ (1 ≤ cdist m x y ∧ cdist m x y ≤ s) :=
      fun h => hnadj ((circ_adj hsm).2 ⟨hx, hy, h.1, h.2⟩)
    have hne : cdist m x y ≠ 0 := fun h0 => hyx (circ_cdist_eq_zero h0 hx hy).symm
    refine ⟨hy, ?_, ?_⟩ <;>
      · simp only [cdist] at a1 a2 b1 b2 hn hne ⊢
        split_ifs at a1 a2 b1 b2 hn hne ⊢ <;> omega
  · rintro ⟨hy, h1, h2⟩
    -- middle vertex `z = x + s`
    obtain ⟨z, hzv, hzlt, hzd⟩ : ∃ z, z = (if x + s < m then x + s else x + s - m) ∧
        z < m ∧ cdist m x z = s :=
      ⟨(x + s) % m, circ_mod_add hx hsm, Nat.mod_lt _ (by omega), circ_cdist_add hx hsm⟩
    have hxz : (circulant m s).Adj x z := (circ_adj hsm).2 ⟨hx, hzlt, by omega, by omega⟩
    have hzy : (circulant m s).Adj z y := by
      refine (circ_adj hsm).2 ⟨hzlt, hy, ?_, ?_⟩ <;>
        · simp only [cdist] at hzd h1 h2 ⊢
          split_ifs at hzv hzd h1 h2 ⊢ <;> omega
    refine ⟨⟨z, hxz, hzy⟩, ?_, ?_⟩
    · intro hyx
      have h0 : cdist m x y = 0 := by rw [hyx]; simp [cdist]
      omega
    · intro hadj
      obtain ⟨_, _, _, h3⟩ := (circ_adj hsm).1 hadj
      omega

lemma circ_N2 {m s x : Nat} (hs : 2 * s + 1 ≤ m) (hx : x < m) :
    (circulant m s).N2 x = (Finset.Icc (s + 1) (2 * s)).image (fun j => (x + j) % m) := by
  ext y
  rw [circ_mem_N2 hs hx, Finset.mem_image]
  constructor
  · rintro ⟨hy, h1, h2⟩
    exact ⟨cdist m x y, Finset.mem_Icc.2 ⟨h1, h2⟩, circ_add_cdist hx hy⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
    have hd := circ_cdist_add (m := m) hx (by omega : j < m)
    exact ⟨Nat.mod_lt _ (by omega), by omega, by omega⟩

lemma circ_cardN2 {m s x : Nat} (hs : 2 * s + 1 ≤ m) (hx : x < m) :
    (circulant m s).cardN2 x = s := by
  have hinj : Set.InjOn (fun j => (x + j) % m) (↑(Finset.Icc (s + 1) (2 * s)) : Set Nat) := by
    intro a ha b hb hab
    have ha' : s + 1 ≤ a ∧ a ≤ 2 * s := Finset.mem_Icc.1 ha
    have hb' : s + 1 ≤ b ∧ b ≤ 2 * s := Finset.mem_Icc.1 hb
    have hab' : (x + a) % m = (x + b) % m := hab
    have h := congrArg (cdist m x) hab'
    rw [circ_cdist_add (j := a) hx (by omega), circ_cdist_add (j := b) hx (by omega)] at h
    exact h
  unfold cardN2
  rw [circ_N2 hs hx, Finset.card_image_of_injOn hinj]
  simp                    -- CHECK: may leave `2 * s + 1 - (s + 1) = s`; finish with `omega`
  omega

/-! ### HTML Thm 3.9 -/

/-- HTML Thm 3.9: for `m ≥ 2s+1` the circulant `Cay(ℤ_m, {1,…,s})` is oriented and every vertex has
`|N⁺| = |N⁺⁺| = s`, i.e. it is interior Seymour with equality.  (No group theory is used.) -/
theorem circulant_interior_seymour (m s : Nat) (hs : 1 ≤ s) (hm : 2 * s + 1 ≤ m) :
    (circulant m s).IsOriented ∧
    ∀ x ∈ (circulant m s).vertices,
      (circulant m s).cardN1 x = s ∧ (circulant m s).cardN2 x = s := by
  refine ⟨circ_oriented hm, ?_⟩
  intro x hx
  have hx' : x < m := Finset.mem_range.1 hx
  exact ⟨circ_cardN1 hm hx', circ_cardN2 hm hx'⟩

/-! ## 7. Pure arithmetic / generic lemmas (no graph structure needed) -/


/-! ## Pure arithmetic / generic lemmas (no graph structure needed) -/

lemma no_layer (k m : Nat) (hm : 0 < m)
    (h : k * m ≤ Nat.choose m 2) : 2 * k + 1 ≤ m := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  rw [Nat.choose_two_right] at h
  have h2 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).1 h
  have e : t + 1 - 1 = t := by omega
  rw [e] at h2
  have h3 : (t + 1) * (2 * k) ≤ (t + 1) * t := by
    calc (t + 1) * (2 * k) = k * (t + 1) * 2 := by ring
      _ ≤ (t + 1) * t := h2
  have h4 : 2 * k ≤ t := Nat.le_of_mul_le_mul_left h3 (by omega)
  omega

theorem maxInDeg_eq_one_iff_bijective {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) :
    (∀ y, (Finset.univ.filter (fun x => f x = y)).card ≤ 1) ↔ Function.Bijective f := by
  rw [← Finite.injective_iff_bijective]
  constructor
  · intro h x x' hxx'
    by_contra hne
    have h2 : 1 < (Finset.univ.filter (fun z => f z = f x)).card := by
      rw [Finset.one_lt_card]
      exact ⟨x, by simp, x', by simp [hxx'.symm], hne⟩
    have := h (f x)
    omega
  · intro hinj y
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp at ha hb
    exact hinj (ha.trans hb.symm)

theorem layer_bound_of_step (s : Nat → Nat) (δ : Nat)
    (h1 : s 1 = δ) (hstep : ∀ j, 1 ≤ j → s (j + 1) ≤ s j - 1) :
    ∀ m, s (m + 2) ≤ δ - (m + 1) := by
  intro m
  induction m with
  | zero =>
    have h : s 2 ≤ s 1 - 1 := hstep 1 le_rfl
    show s 2 ≤ δ - (0 + 1)
    omega
  | succ m ih =>
    have h : s (m + 3) ≤ s (m + 2) - 1 := hstep (m + 2) (by omega)
    show s (m + 3) ≤ δ - (m + 1 + 1)
    omega

theorem interior_lower_bound (δ k intC extC backC outC : Nat)
    (hout : δ ≤ outC) (hsplit : outC = backC + intC + extC)
    (hback : backC = 0)
    (hlayer : extC ≤ δ - (k + 1)) (hk : k + 1 ≤ δ) :
    k + 1 ≤ intC := by omega

/-- Back arcs forced by interior deficiency (no load balance, no minimality). -/
theorem back_ge_deficiency (δ k intC extC backC outC : Nat)
    (hout : δ ≤ outC) (hsplit : outC = backC + intC + extC)
    (hlayer : extC ≤ δ - (k + 1)) (hk : k + 1 ≤ δ) :
    (k + 1) - intC ≤ backC := by omega

theorem too_few_interior_old (δ k intC extC backC outC : Nat)
    (hout : δ ≤ outC) (hsplit : outC = backC + intC + extC)
    (hlayer : extC ≤ δ - (k + 1)) (hk : k + 1 ≤ δ)
    (hdef : intC < k + 1) : 0 < backC := by omega

theorem interior_ge_of_layers {β : Type*} [DecidableEq β]
    (out A B : Finset β) (delta k : Nat)
    (hdeg : delta ≤ out.card)
    (hsub : out ⊆ A ∪ B)            -- BFS + no back arcs: A = R_k, B = R_{k+1}
    (hB : B.card ≤ delta - k)       -- from the layer formula
    (hk : k ≤ delta) :
    k ≤ (out ∩ A).card := by
  have h1 : out ⊆ (out ∩ A) ∪ B := by
    intro x hx
    rcases Finset.mem_union.mp (hsub hx) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, h⟩)
    · exact Finset.mem_union_right _ h
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  omega

theorem chain_ends_measure {α : Type*} (μ : α → Nat) (P Closes : α → Prop)
    (h0 : ∃ a, P a)
    (hstep : ∀ a, P a → Closes a ∨ ∃ b, P b ∧ μ b < μ a) :
    ∃ a, P a ∧ Closes a := by
  obtain ⟨a, ha, hmin⟩ :=
    (InvImage.wf μ wellFounded_lt).has_min {a | P a} h0
  rcases hstep a ha with hc | ⟨b, hb, hlt⟩
  · exact ⟨a, ha, hc⟩
  · exact absurd hlt (hmin b hb)

theorem int_not_too_low
    (δ k int_d fwd_d back_d : Nat)
    (h_deg   : δ ≤ int_d + fwd_d + back_d)   -- out-degree ≥ δ
    (h_noback : back_d = 0)
    (h_case1 : fwd_d + k ≤ δ)                -- case 1: no extra forward arcs
    : ¬ int_d < k := by
  intro h_low
  omega

theorem interior_degree_rigidity_old
  (k : Nat) (int_count : Nat)
  (h_not_too_low : int_count < k → False)
  (h_not_too_high : k < int_count → False)
  : int_count = k := by
  rcases lt_trichotomy int_count k with h_lt | h_eq | h_gt
  · exact absurd h_lt (fun h => h_not_too_low h)
  · exact h_eq
  · exact absurd h_gt (fun h => h_not_too_high h)

theorem node_interior_degree_eq_k_old
  (k : Nat) (int_deg : Nat)
  (h_lower_bound : k ≤ int_deg)
  (h_upper_bound : int_deg ≤ k)
  : int_deg = k := by
  omega

theorem oriented_arcs_le {α : Type*} [DecidableEq α] (R : Finset α)
    (A : Finset (α × α)) (hA : A ⊆ R.offDiag)
    (hanti : ∀ p ∈ A, (p.2, p.1) ∉ A) :
    2 * A.card ≤ R.card * R.card - R.card := by
  have hsw : (A.image Prod.swap) ⊆ R.offDiag := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have := Finset.mem_offDiag.mp (hA hq)
    exact Finset.mem_offDiag.mpr ⟨this.2.1, this.1, fun h => this.2.2 h.symm⟩
  have hdis : Disjoint A (A.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro p hpA hpI
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hpI
    exact hanti q hq hpA
  have hcard : (A.image Prod.swap).card = A.card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  have := Finset.card_le_card (Finset.union_subset hA hsw)
  rw [Finset.card_union_of_disjoint hdis, hcard, Finset.offDiag_card] at this
  omega

theorem no_layer_past_third (δ : Nat) (hδ : 1 ≤ δ)
    (hlayer : ∀ i, 1 ≤ i → i ≤ δ → 3 * i ≤ δ) : False := by
  have := hlayer (δ / 3 + 1) (by omega) (by omega)
  omega

theorem last_layer_le (δ i : Nat) (h : 3 * i ≤ δ) : i ≤ δ / 3 := by omega

theorem first_forbidden (δ : Nat) : ¬ (3 * (δ / 3 + 1) ≤ δ) := by omega

/-! (The earlier `feasibility` / `layers_collapse` assumed interior degree `i`, which is
    incorrect; they are superseded by the `_pred` versions below, built on the witness degree `i - 1`.) -/

/-- Capacity with the witness interior degree `i - 1` (HTML Thm 3.4/3.11).  Only an
*upper* bound `n ≤ δ - i + 1` on the layer size is needed (all the HTML proves). -/
theorem feasibility_pred (n i δ : Nat) (hn : n ≤ δ - i + 1) (hpos : 0 < n)
    (hi1 : 1 ≤ i) (hi : i ≤ δ)
    (h : 2 * (n * (i - 1)) ≤ n * n - n) : 3 * i ≤ δ + 2 := by
  have h2 : n * (2 * (i - 1)) ≤ n * (n - 1) := by
    have e1 : n * (2 * (i - 1)) = 2 * (n * (i - 1)) := Nat.mul_left_comm n 2 (i - 1)
    have e2 : n * (n - 1) = n * n - n := Nat.mul_sub_one n n
    rw [e1, e2]
    exact h
  have h3 : 2 * (i - 1) ≤ n - 1 := Nat.le_of_mul_le_mul_left h2 hpos
  omega

/-- Layers collapse at depth `(δ+2)/3 + 1` once `δ ≥ 2` (for `δ = 1` the argument ends
in the last layer instead, HTML Thm 3.9). -/
theorem layers_collapse_pred (δ : Nat) (hδ : 2 ≤ δ) (s : Nat → Nat)
    (hsize : ∀ i, 1 ≤ i → i ≤ δ → s i ≤ δ - i + 1)
    (hne : ∀ i, 1 ≤ i → i ≤ δ → 0 < s i)
    (hcap : ∀ i, 1 ≤ i → i ≤ δ → 2 * (s i * (i - 1)) ≤ s i * s i - s i) :
    False := by
  have hi1 : 1 ≤ (δ + 2) / 3 + 1 := by omega
  have hi2 : (δ + 2) / 3 + 1 ≤ δ := by omega
  have h3 := feasibility_pred (s ((δ + 2) / 3 + 1)) ((δ + 2) / 3 + 1) δ
    (hsize _ hi1 hi2) (hne _ hi1 hi2) hi1 hi2 (hcap _ hi1 hi2)
  omega

section OutdegCount
variable {α : Type} [DecidableEq α] {G : FiniteGraph α}

/-- `Σ_{v∈S} |N⁺(v) ∩ S|` counts the arcs inside `S`; in an oriented graph there are at most one per pair. -/
lemma sum_outdeg_in_le (hG : G.IsOriented) {S : Finset α}
    (hS : ∀ v ∈ S, v ∈ G.vertices) :
    2 * ∑ v ∈ S, (G.N1 v ∩ S).card ≤ S.card * S.card - S.card := by
  let A : Finset (α × α) := S.biUnion fun v => (G.N1 v ∩ S).image fun w => (v, w)
  have hAcard : A.card = ∑ v ∈ S, (G.N1 v ∩ S).card := by
    rw [Finset.card_biUnion]                      -- CHECK: older/newer disjointness argument form
    · refine Finset.sum_congr rfl fun v _ => ?_
      exact Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2)
    · intro v _ v' _ hvv'
      refine Finset.disjoint_left.2 ?_
      intro p hp hp'
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨w', _, hw'⟩ := Finset.mem_image.1 hp'
      exact hvv' (Prod.mk.inj hw').1.symm
  have hsub : A ⊆ S.offDiag := by
    intro p hp
    obtain ⟨v, hv, hp'⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp'
    obtain ⟨hw1, hw2⟩ := Finset.mem_inter.1 hw
    refine Finset.mem_offDiag.2 ⟨hv, hw2, ?_⟩
    intro hvw
    have hvw' : v = w := hvw
    subst hvw'
    exact hG.1 v (hS v hv) (mem_N1.1 hw1)
  have hanti : ∀ p ∈ A, (p.2, p.1) ∉ A := by
    intro p hp hq
    obtain ⟨v, hv, hp'⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp'
    obtain ⟨v', hv', hq'⟩ := Finset.mem_biUnion.1 hq
    obtain ⟨w', hw', hq''⟩ := Finset.mem_image.1 hq'
    have hq3 : (v', w') = (w, v) := hq''
    obtain ⟨e1, e2⟩ := Prod.mk.inj hq3
    have hvw : G.Adj v w := mem_N1.1 (Finset.mem_inter.1 hw).1
    have hwv : G.Adj w v := by
      have h' : G.Adj v' w' := mem_N1.1 (Finset.mem_inter.1 hw').1
      rw [e1, e2] at h'
      exact h'
    have hveq : v = w := hG.2 v w hvw hwv
    subst hveq
    exact hG.1 v (hS v hv) hvw
  have hle := oriented_arcs_le S A hsub hanti      -- 2 * A.card ≤ |S| * |S| - |S|
  rw [hAcard] at hle
  exact hle

end OutdegCount

/-! ## 4. Minimum out-degree vertices -/

section MinDeg
variable {α : Type} [DecidableEq α] (G : FiniteGraph α)

/-- Spec: `u` is a vertex of minimum out-degree. -/
def IsMinOutDeg (u : α) : Prop :=
  u ∈ G.vertices ∧ ∀ v ∈ G.vertices, G.cardN1 u ≤ G.cardN1 v

lemma exists_minOutDeg {G : FiniteGraph α} (h : G.vertices.Nonempty) :
    ∃ u, G.IsMinOutDeg u := by
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image G.vertices G.cardN1 h
  exact ⟨u, hu, hmin⟩

end MinDeg

section MinDegOrder
variable {α : Type} [LinearOrder α] (G : FiniteGraph α)

def minDegVertices : Finset α :=
  G.vertices.filter fun u => ∀ v ∈ G.vertices, G.cardN1 u ≤ G.cardN1 v

lemma mem_minDegVertices {G : FiniteGraph α} {u : α} :
    u ∈ G.minDegVertices ↔ G.IsMinOutDeg u := by
  unfold minDegVertices IsMinOutDeg
  exact Finset.mem_filter

end MinDegOrder

/-- The invariant, stated once. `size j` is the number of nodes in layer `j`. -/
structure ShrinkingProfile (size : Nat → Nat) (delta : Nat) : Prop where
  first : size 1 = delta
  step  : ∀ j, 1 ≤ j → size (j + 1) = size j - 1

namespace ShrinkingProfile
variable {size : Nat → Nat} {delta : Nat}

/-- Cleaner form: index `m + 1` instead of `m + 2`, so the base case is `first`. -/
theorem size_succ (h : ShrinkingProfile size delta) (m : Nat) :
    size (m + 1) = delta - m := by
  induction m with
  | zero => simpa using h.first
  | succ m ih =>
    rw [h.step (m + 1) (by omega), ih]
    omega

theorem size_add_two (h : ShrinkingProfile size delta) (m : Nat) :
    size (m + 2) = delta - (m + 1) :=
  h.size_succ (m + 1)

/-- Free consequence: layers are empty from index `delta + 1` on. -/
theorem size_eq_zero (h : ShrinkingProfile size delta) {j : Nat}
    (hj : delta < j) : size j = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [h.size_succ]; omega

end ShrinkingProfile

/-! ### Lexicographic helpers (used for the four-metric layer profile) -/

lemma lex_lt_of_fst_lt {β : Type*} [LT β] {a a' : Nat} {r r' : β} (h : a < a') :
    toLex (a, r) < toLex (a', r') := by
  rw [Prod.Lex.lt_iff]; exact Or.inl h

lemma lex_lt_of_eq_of_lt {β : Type*} [LT β] {a a' : Nat} {r r' : β}
    (h : a = a') (hr : r < r') : toLex (a, r) < toLex (a', r') := by
  rw [Prod.Lex.lt_iff]; exact Or.inr ⟨h, hr⟩


/-! ## 5. NEGraph: the foundation -/

/-- A graph that is nonempty by construction. -/
structure NEGraph (α : Type) [LinearOrder α] where
  G : FiniteGraph α
  nonempty : G.vertices.Nonempty

namespace NEGraph
variable {α : Type} [LinearOrder α] (N : NEGraph α)

/-! ### Root (total: no Option) -/

lemma minDeg_nonempty : N.G.minDegVertices.Nonempty := by
  obtain ⟨u, hu⟩ := exists_minOutDeg N.nonempty
  exact ⟨u, mem_minDegVertices.2 hu⟩

/-- Total: no Option. Ties go to the smallest vertex. -/
def root : α := N.G.minDegVertices.min' N.minDeg_nonempty

lemma root_spec : N.G.IsMinOutDeg N.root :=
  mem_minDegVertices.1 (Finset.min'_mem _ _)

lemma root_mem : N.root ∈ N.G.vertices := N.root_spec.1

/-- `delta` is the minimum out-degree, i.e. the out-degree of the root. -/
def delta : Nat := N.G.cardN1 N.root

lemma delta_le (v : α) (hv : v ∈ N.G.vertices) : N.delta ≤ N.G.cardN1 v :=
  N.root_spec.2 v hv

/-! ### BFS layers (total) -/

/-- BFS layer n from the root. -/
def getLayer (n : Nat) : Finset α := N.G.layer N.root n

/-- Vertices at distance < n. -/
def getSeen (n : Nat) : Finset α := N.G.seen N.root n

/-- Layers 0..card as a list: the whole BFS in one object. -/
def bfsLayers : List (Finset α) :=
  (List.range (N.G.vertices.card + 1)).map N.getLayer

lemma getLayer_zero : N.getLayer 0 = {N.root} :=
  layer_zero_of_mem N.root_mem

lemma getLayer_one : N.getLayer 1 = N.G.N1 N.root \ {N.root} :=
  layer_one_eq N.root_mem

lemma getLayer_disjoint_seen (n : Nat) : Disjoint (N.getLayer n) (N.getSeen n) :=
  disjoint_layer_seen (G := N.G) N.root n

lemma disjoint_getLayers {m n : Nat} (h : m < n) :
    Disjoint (N.getLayer m) (N.getLayer n) :=
  disjoint_layers (G := N.G) (s := N.root) h

lemma getLayer_subset_vertices (n : Nat) : N.getLayer n ⊆ N.G.vertices :=
  layer_subset_vertices (G := N.G) N.root n

lemma getSeen_succ (n : Nat) : N.getSeen (n + 1) = N.getSeen n ∪ N.getLayer n := rfl

/-! ### Distances.  `distOpt` is the honest Option; `dist` is total, and sends
    unreachable vertices to the sentinel `card + 1`. -/

def distOpt (v : α) : Option Nat :=
  (List.range (N.G.vertices.card + 1)).find? fun n => decide (v ∈ N.getLayer n)

/-- Total distance from the root.  Unreachable vertices get `card + 1`. -/
def dist (v : α) : Nat := (N.distOpt v).getD (N.G.vertices.card + 1)

lemma distOpt_spec {v : α} {n : Nat} (h : N.distOpt v = some n) : v ∈ N.getLayer n := by
  unfold distOpt at h
  exact of_decide_eq_true (List.find?_some (p := fun k => decide (v ∈ N.getLayer k)) h)


lemma dist_eq_of_distOpt {v : α} {n : Nat} (h : N.distOpt v = some n) : N.dist v = n := by
  simp [dist, h]

/-- A reached vertex lies in the layer given by its (total) distance. -/
lemma mem_getLayer_dist {v : α} {n : Nat} (h : N.distOpt v = some n) :
    v ∈ N.getLayer (N.dist v) := by
  rw [N.dist_eq_of_distOpt h]
  exact N.distOpt_spec h

/-- Rank of `v` inside its own layer (total). -/
def lexId (v : α) : Nat := ((N.getLayer (N.dist v)).sort (· ≤ ·)).idxOf v

/-- (dist, lexId) in one go (total). -/
def coord (v : α) : Nat × Nat := (N.dist v, N.lexId v)

/-! ### Components -/

/-- Everything BFS reaches: the root's component. -/
def reached : Finset α := N.G.vertices.filter fun v => (N.distOpt v).isSome

/-- Everything else: the other components. -/
def unreached : Finset α := N.G.vertices.filter fun v => (N.distOpt v).isNone

/-! ### Neighbor sets -/

/-- Common out-neighbors of an arc u → v. -/
def getIntNbrs (u v : α) : Finset α := N.G.interiorNbrs u v

/-- Second out-neighbors of u that v points to, for an arc u → v. -/
def getExtNbrs (u v : α) : Finset α := N.G.exteriorNbrs u v

/-- Out-neighbors of v in a strictly earlier layer.
    (For an unreached `v`, `dist v = card + 1`, so this is its out-neighbors in the
    root's component.) -/
def getBackNbrs (v : α) : Finset α := N.G.N1 v ∩ N.getSeen (N.dist v)

/-- Back out-neighbors of v in the immediately previous layer (dist - 1). -/
def getConnBacks (v : α) : Finset α :=
  match N.dist v with
  | 0     => ∅
  | n + 1 => N.G.N1 v ∩ N.getLayer n

/-- Back out-neighbors of v in a layer before dist - 1 (layers 0..dist-2). -/
def getDiscBacks (v : α) : Finset α :=
  match N.dist v with
  | 0     => ∅
  | n + 1 => N.G.N1 v ∩ N.getSeen n

/-- The two pieces partition the back neighbors. -/
lemma backNbrs_eq_conn_union_disc (v : α) :
    N.getBackNbrs v = N.getConnBacks v ∪ N.getDiscBacks v := by
  unfold getBackNbrs getConnBacks getDiscBacks
  cases h : N.dist v with
  | zero =>
    show N.G.N1 v ∩ N.getSeen 0 = ∅ ∪ ∅
    simp [getSeen]
  | succ n =>
    show N.G.N1 v ∩ N.getSeen (n + 1) = N.G.N1 v ∩ N.getLayer n ∪ N.G.N1 v ∩ N.getSeen n
    rw [N.getSeen_succ, Finset.inter_union_distrib_left, Finset.union_comm]

lemma disjoint_conn_disc (v : α) :
    Disjoint (N.getConnBacks v) (N.getDiscBacks v) := by
  unfold getConnBacks getDiscBacks
  cases h : N.dist v with
  | zero =>
    show Disjoint (∅ : Finset α) ∅
    simp
  | succ n =>
    show Disjoint (N.G.N1 v ∩ N.getLayer n) (N.G.N1 v ∩ N.getSeen n)
    exact (N.getLayer_disjoint_seen n).mono
      Finset.inter_subset_right Finset.inter_subset_right

/-- No back arcs of either kind, anywhere. -/
def NoBackArcs : Prop :=
  ∀ v, N.getConnBacks v = ∅ ∧ N.getDiscBacks v = ∅

lemma noBackArcs_iff : N.NoBackArcs ↔ ∀ v, N.getBackNbrs v = ∅ := by
  constructor
  · intro h v
    rw [backNbrs_eq_conn_union_disc, (h v).1, (h v).2]
    simp
  · intro h v
    have h' := h v
    rw [backNbrs_eq_conn_union_disc] at h'
    exact Finset.union_eq_empty.1 h'


/-! ### Forward pairs and interior arcs (all rooted at `N.root`, so no root argument) -/

/-! (The interior-arc machinery below belongs to the earlier two-metric MCE; the
    revised Def 2.9 does not use it.  Kept because it compiles; delete if unwanted.) -/

/-- Forward pair: arc u → v going from layer n to layer n+1. -/
def IsForwardPair (u v : α) : Prop :=
  N.G.Adj u v ∧ N.dist v = N.dist u + 1

instance (u v : α) : Decidable (N.IsForwardPair u v) := by
  unfold IsForwardPair; infer_instance

/-- All interior arcs, over every forward pair. -/
def allInteriorArcs : Finset (α × α) :=
  ((N.G.vertices ×ˢ N.G.vertices).filter fun p => N.IsForwardPair p.1 p.2).biUnion
    fun p => N.G.interiorArcs p.1 p.2

def interiorOutDegree (x : α) : Nat :=
  (N.allInteriorArcs.filter (fun a => a.1 = x)).card

def interiorInDegree (x : α) : Nat :=
  (N.allInteriorArcs.filter (fun a => a.2 = x)).card

def totalInteriorDegree (x : α) : Nat :=
  N.interiorInDegree x + N.interiorOutDegree x

def maxTotalInteriorDegree : Nat :=
  N.G.vertices.sup fun w => N.totalInteriorDegree w

def interiorArcCount : Nat := N.allInteriorArcs.card

/-! ### Order on vertices -/

/-- (distance from root, vertex). Unreachable vertices sort after every layer. -/
def rootKey (v : α) : Nat ×ₗ α := toLex (N.dist v, v)

/-- BFS-Lex order: by layer, then by position within the layer. -/
def Lt (a b : α) : Prop := N.rootKey a < N.rootKey b

lemma rootKey_injective : Function.Injective N.rootKey := by
  intro a b h
  have := congrArg (fun p => (ofLex p).2) h
  simpa [rootKey] using this

/-- Well-founded whenever `<` on `α` is (true for `Nat`). -/
theorem Lt_wf [WellFoundedLT α] : WellFounded N.Lt :=
  InvImage.wf N.rootKey wellFounded_lt

/-! ### Counterexamples (HTML Def 2.7, Rem 2.3) -/

def IsCounterexample : Prop := N.G.IsCounterexample

lemma root_irrefl (hC : N.IsCounterexample) : ¬ N.G.Adj N.root N.root :=
  hC.1.1 N.root N.root_mem

/-- HTML Rem 2.3: the root is non-Seymour, so `|N⁺⁺(v₀)| ≤ δ - 1`. -/
lemma root_nonSeymour (hC : N.IsCounterexample) : N.G.cardN2 N.root < N.delta :=
  (FiniteGraph.isNonSeymour_iff (G := N.G) N.root).1 (hC.2.2 N.root N.root_mem)

/-- HTML Rem 2.2 / Thm 2.1 hypothesis: every vertex is reachable from the root. -/
def AllReached : Prop := N.unreached = ∅

/-! ### Layer metrics (HTML Def 2.8 / 2.9, revised draft) -/

/-- In-degree. -/
def inDeg (v : α) : Nat := (N.G.vertices.filter fun u => N.G.Adj u v).card

/-- `d⁺_{G[R_ℓ]}(v)`: out-degree of `v` inside layer `ℓ`. -/
def layerOutDeg (ℓ : Nat) (v : α) : Nat := (N.G.N1 v ∩ N.getLayer ℓ).card

/-- Metric 1: `int(G,ℓ) = |A(G[R_ℓ])|`. -/
def intBurden (ℓ : Nat) : Nat := (N.getLayer ℓ).sum fun v => N.layerOutDeg ℓ v

/-- `d⁻_{G[R_ℓ]}(v)`: in-degree of `v` inside layer `ℓ`. -/
def layerInDeg (ℓ : Nat) (v : α) : Nat := ((N.getLayer ℓ).filter fun u => N.G.Adj u v).card

/-- Metric 2 (revised, intra-layer): `bur(G,ℓ) = max_{v ∈ R_ℓ} |d⁻_{G[R_ℓ]}(v) - d⁺_{G[R_ℓ]}(v)|`.
The whole-graph version is forced to be ≥ 2 by the layer sizes (in-degree δ+2 vs out-degree δ on the witness),
so it cannot serve as a minimized quantity; the intra-layer version is 0 on the witness. -/
def degBurden (ℓ : Nat) : Nat :=
  (N.getLayer ℓ).sup fun v => Int.natAbs ((N.layerInDeg ℓ v : Int) - (N.layerOutDeg ℓ v : Int))

/-- Metric 3: `disp⁺(G,ℓ) = max_{u,v ∈ R_ℓ} |d⁺_{G[R_ℓ]}(u) - d⁺_{G[R_ℓ]}(v)|`. -/
def outDispersion (ℓ : Nat) : Nat :=
  (N.getLayer ℓ ×ˢ N.getLayer ℓ).sup fun p =>
    Int.natAbs ((N.layerOutDeg ℓ p.1 : Int) - (N.layerOutDeg ℓ p.2 : Int))

/-- Metric 4: `exc⁺(G,ℓ) = Σ_{v ∈ R_ℓ} max(0, d⁺(v) - δ)`. -/
def outExcess (ℓ : Nat) : Nat := (N.getLayer ℓ).sum fun v => N.G.cardN1 v - N.delta

/-- The four metrics of layer `ℓ`, in priority `int > bur > disp⁺ > exc⁺`. -/
def layerMetric (ℓ : Nat) : Nat ×ₗ Nat ×ₗ Nat ×ₗ Nat :=
  toLex (N.intBurden ℓ, toLex (N.degBurden ℓ, toLex (N.outDispersion ℓ, N.outExcess ℓ)))

/-- Lexicographic comparison of full profiles `Φ`: the first differing layer `ℓ` decides
(earlier layers dominate; HTML Def 2.9). -/
def ProfileLT (M K : NEGraph α) : Prop :=
  ∃ ℓ, (∀ j, j < ℓ → M.layerMetric j = K.layerMetric j) ∧ M.layerMetric ℓ < K.layerMetric ℓ

/-! ### Witness-layer vocabulary -/

/-- Number of vertices in layer `k`. -/
def size (k : Nat) : Nat := (N.getLayer k).card

/-- `v ∈ R_k` is interior Seymour when `|N⁺(v) ∩ R_k| ≤ |N⁺⁺(v) ∩ R_k|`. -/
def IsInteriorSeymour (k : Nat) (v : α) : Prop :=
  (N.G.N1 v ∩ N.getLayer k).card ≤ (N.G.N2 v ∩ N.getLayer k).card

/-- Structural witness condition on layer `k`: each vertex of `R_k` has intra-layer out-degree `k`,
reaches all of `R_{k+1}`, and is interior Seymour. -/
def IsWitnessLayer (k : Nat) : Prop :=
  ∀ v ∈ N.getLayer k,
    N.layerOutDeg k v = k ∧
    N.getLayer (k + 1) ⊆ N.G.N1 v ∧
    N.IsInteriorSeymour k v

/-- (added) Layer sizes shrink by at least one from layer 1 on (HTML Lemma 3.3). -/
def ShrinksLE : Prop := ∀ j, 1 ≤ j → N.size (j + 1) ≤ N.size j - 1

/-- (added) A minimum counterexample: a counterexample such that no counterexample has a
lexicographically smaller layer profile. -/
def IsMinimumCounterexample : Prop :=
  N.IsCounterexample ∧ ∀ M : NEGraph α, M.IsCounterexample → ¬ ProfileLT M N

lemma not_mce_of_profile_lt {M : NEGraph α} (hMc : M.IsCounterexample) (ℓ₀ : Nat)
    (hprev : ∀ j, j < ℓ₀ → M.layerMetric j = N.layerMetric j)
    (hlt : M.layerMetric ℓ₀ < N.layerMetric ℓ₀) :
    ¬ N.IsMinimumCounterexample :=
  fun hmin => hmin.2 M hMc (Exists.intro ℓ₀ ⟨hprev, hlt⟩)

/-- (added) `|R_1| = δ` when the root has no loop. -/
lemma size_one (hirr : ¬ N.G.Adj N.root N.root) : N.size 1 = N.delta := by
  have h : N.getLayer 1 = N.G.N1 N.root := by
    rw [N.getLayer_one]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro hx rfl
    exact hirr (FiniteGraph.mem_N1.1 hx)
  show (N.getLayer 1).card = N.G.cardN1 N.root
  rw [h]
  rfl

/-! ### Partition of `N⁺(v)` and forward completeness -/

lemma card_N1_eq_inter_layer_add {k : Nat} (hk : N.G.NoBackAt N.root k)
    {v : α} (hv : v ∈ N.getLayer k) :
    N.G.cardN1 v = (N.G.N1 v ∩ N.getLayer k).card + (N.G.N1 v ∩ N.getLayer (k + 1)).card :=
  card_eq_inter_add_inter (N1_subset_layers (G := N.G) (s := N.root) (k := k) hk hv)
    (N.disjoint_getLayers (by omega))

/-- For `u ∈ R_k`, `v ∈ R_{k+1}` with no back arcs at `k`, `k + 1` and `R_{k+1} ⊆ N⁺(u)`:
`int(u, v) = N⁺(v) ∩ R_{k+1}`. -/
lemma interiorNbrs_eq_inter_layer_succ {k : Nat}
    (hk : N.G.NoBackAt N.root k) (hk1 : N.G.NoBackAt N.root (k + 1))
    {u v : α} (hu : u ∈ N.getLayer k) (hv : v ∈ N.getLayer (k + 1))
    (huv : N.G.Adj u v) (hfull : N.getLayer (k + 1) ⊆ N.G.N1 u) :
    N.G.interiorNbrs u v = N.G.N1 v ∩ N.getLayer (k + 1) := by
  ext w
  simp only [Finset.mem_inter, mem_interiorNbrs]
  constructor
  · rintro ⟨_, huw, hvw⟩
    have hw1 : w ∈ N.getLayer k ∪ N.getLayer (k + 1) :=
      N1_subset_layers (G := N.G) (s := N.root) (k := k) hk hu (mem_N1.2 huw)
    have hw2 : w ∈ N.getLayer (k + 1) ∪ N.getLayer (k + 2) :=
      N1_subset_layers (G := N.G) (s := N.root) (k := k + 1) hk1 hv (mem_N1.2 hvw)
    rcases Finset.mem_union.1 hw1 with h | h
    · exfalso
      have hdis : Disjoint (N.getLayer k) (N.getLayer (k + 1) ∪ N.getLayer (k + 2)) :=
        Finset.disjoint_union_right.2
          ⟨N.disjoint_getLayers (by omega), N.disjoint_getLayers (by omega)⟩
      exact Finset.disjoint_left.1 hdis h hw2
    · exact ⟨mem_N1.2 hvw, h⟩
  · rintro ⟨hvw, hw⟩
    exact ⟨huv, mem_N1.1 (hfull hw), mem_N1.1 hvw⟩

/-- Part (1) strict excess: when every `v ∈ W` satisfies `k + 1 ≤ |int(u, v)|` and some
    `v' ∈ W` satisfies `k + 2 ≤ |int(u, v')|`, the total interior sum exceeds `|W| * (k + 1)`
    by at least `1`. -/
lemma sum_interiorNbrs_ge_mul_add_one {k : Nat}
    (W : Finset α) (u : α)
    (hge : ∀ v ∈ W, k + 1 ≤ (N.G.interiorNbrs u v).card)
    {v' : α} (hv' : v' ∈ W) (hstrict : k + 2 ≤ (N.G.interiorNbrs u v').card) :
    W.card * (k + 1) + 1 ≤ ∑ v ∈ W, (N.G.interiorNbrs u v).card :=
  sum_ge_mul_add_one_of_strict (fun v => (N.G.interiorNbrs u v).card) (k + 1) hge hv' hstrict

/-- Part (2) exterior cap sharpening: if `d⁺(v') ≥ δ` and `|int(u, v')| ≥ k + 2`, then
    `|ext(u, v')| ≤ δ - (k + 2)`. -/
lemma ext_card_le_sub_add_two (hO : N.G.IsOriented) {k : Nat}
    {u v' : α} (huv' : N.G.Adj u v')
    (hv'_deg : N.G.cardN1 v' ≤ N.delta)
    (hint_ge : k + 2 ≤ (N.G.interiorNbrs u v').card) :
    (N.G.exteriorNbrs u v').card ≤ N.delta - (k + 2) := by
  have hpart : N.G.cardN1 v' =
      (N.G.interiorNbrs u v').card + (N.G.exteriorNbrs u v').card :=
    card_N1_eq_int_add_ext hO huv'
  omega

theorem interior_lower_bound_of_size {k : Nat}
    (hk : N.G.NoBackAt N.root k)
    (hkδ : k ≤ N.delta)
    (hsize : N.size (k + 1) ≤ N.delta - k)
    {v : α} (hv : v ∈ N.getLayer k) :
    k ≤ N.layerOutDeg k v := by
  have hdeg := N.delta_le v (N.getLayer_subset_vertices k hv)
  have hpart := N.card_N1_eq_inter_layer_add hk hv
  have hfwd : (N.G.N1 v ∩ N.getLayer (k + 1)).card ≤ N.size (k + 1) :=
    Finset.card_le_card Finset.inter_subset_right
  unfold layerOutDeg
  omega

theorem forward_complete_of_intra_eq {k : Nat}
    (hk : N.G.NoBackAt N.root k)
    (hsize : N.size (k + 1) ≤ N.delta - k)
    {v : α} (hv : v ∈ N.getLayer k) (hint : N.layerOutDeg k v = k) :
    N.getLayer (k + 1) ⊆ N.G.N1 v := by
  have hdeg := N.delta_le v (N.getLayer_subset_vertices k hv)
  have hpart := N.card_N1_eq_inter_layer_add hk hv
  have hcard : (N.getLayer (k + 1)).card ≤ (N.G.N1 v ∩ N.getLayer (k + 1)).card := by
    dsimp [layerOutDeg, size] at *
    omega
  have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hcard
  intro w hw
  have : w ∈ N.G.N1 v ∩ N.getLayer (k + 1) := heq.symm ▸ hw
  exact (Finset.mem_inter.1 this).1

theorem isWitnessLayer_zero (hirr : ¬ N.G.Adj N.root N.root) : N.IsWitnessLayer 0 := by
  intro v hv
  rw [N.getLayer_zero, Finset.mem_singleton] at hv
  subst hv
  have h0 : N.G.N1 N.root ∩ N.getLayer 0 = ∅ := by
    ext x
    rw [N.getLayer_zero]
    simp only [Finset.mem_inter, FiniteGraph.mem_N1, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro hx rfl
    exact hirr hx
  refine ⟨?_, ?_, ?_⟩
  · simp [layerOutDeg, h0]
  · rw [N.getLayer_one]; exact Finset.sdiff_subset
  · simp [IsInteriorSeymour, h0]

/-- Direct proof of `IsInteriorSeymour k v` once the witness gives intra-layer
first and second out-degree `k` for `v ∈ N.getLayer k`. -/
theorem interiorSeymour_of_witness_deg {k : Nat} {v : α}
    (h1 : N.layerOutDeg k v = k)
    (h2 : k ≤ (N.G.N2 v ∩ N.getLayer k).card) :
    N.IsInteriorSeymour k v := by
  dsimp [IsInteriorSeymour, layerOutDeg] at *
  omega


/-- Counting core of HTML Thm 4.2.  Let `x → y` be the BFS-Lex first back arc, so
`d⁺(y) = δ` and (interior-Seymour bound) `d⁺(x) = δ`, and suppose the out-neighbourhoods
are disjoint ("disjoint children").  Then every vertex of `N⁺(y)` is a two-step target
of `x` (oriented: `x ∉ N⁺(y)`), so `|N⁺⁺(x)| ≥ δ = d⁺(x)`: contradiction. -/
theorem disc_back_arc_contradiction (hC : N.IsCounterexample) {x y : α}
    (hxy : N.G.Adj x y) (hdisj : ∀ w, N.G.Adj y w → ¬ N.G.Adj x w)
    (hx : N.G.cardN1 x ≤ N.delta) (hy : N.delta ≤ N.G.cardN1 y) : False := by
  have hS : N.G.IsSeymour x := seymour_of_disjoint_out hC.1 hxy hdisj (hx.trans hy)
  have hns := (FiniteGraph.isNonSeymour_iff (G := N.G) x).1 (hC.2.2 x hxy.mem_vertices.1)
  unfold FiniteGraph.IsSeymour at hS
  omega


/-- If every `y ∈ R_{k-1}` reaches all of `R_k`, no `x ∈ R_k` has an arc `x → y` into `R_{k-1}`
(it would form a digon with `y → x`). -/
theorem no_back_arc_to_prev_layer (hO : N.G.IsOriented) {k : Nat}
    (hfull : ∀ y ∈ N.getLayer (k - 1), N.getLayer k ⊆ N.G.N1 y)
    {x : α} (hx : x ∈ N.getLayer k) :
    N.G.N1 x ∩ N.getLayer (k - 1) = ∅ := by
  ext y
  simp only [Finset.mem_inter, mem_N1, Finset.notMem_empty, iff_false, not_and]
  intro hxy hy
  have hyx : N.G.Adj y x := mem_N1.1 (hfull y hy hx)
  have hxeq : x = y := hO.2 x y hxy hyx
  subst hxeq
  exact hO.1 x (N.getLayer_subset_vertices k hx) hxy

/-- If `x` dominates the entire next BFS layer `N.layer (N.dist x + 1)` and `v` is in
that layer, then `v` cannot have a back arc to `x` in an oriented graph. -/
theorem no_first_connected_back_arc
    (hO : N.G.IsOriented) {v x : α}
    (hvL : v ∈ N.getLayer (N.dist x + 1))
    (hvx : N.G.Adj v x)
    (hlayer : N.getLayer (N.dist x + 1) ⊆ N.G.N1 x) :
    False := by
  have hxv : N.G.Adj x v := mem_N1.1 (hlayer hvL)
  have hxeq : x = v := hO.2 x v hxv hvx
  subst hxeq
  exact hO.1 x hvx.mem_vertices.1 hvx

/-- If every node in the witness at layer `d` dominates `N.layer (d + 1)`, then no
vertex `v` in `N.layer (d + 1)` can have a back arc to any witness node `x`. -/
theorem no_back_arc_from_next_layer_of_dominating
    (hO : N.G.IsOriented) {d : Nat} {W : Finset α}
    (hdom : ∀ x ∈ W, N.dist x = d ∧ N.getLayer (d + 1) ⊆ N.G.N1 x)
    {x v : α} (hxW : x ∈ W) (hv : v ∈ N.getLayer (d + 1)) :
    ¬ N.G.Adj v x := by
  intro hvx
  obtain ⟨hxd, hlayer⟩ := hdom x hxW
  have hvL : v ∈ N.getLayer (N.dist x + 1) := by
    rw [hxd]
    exact hv
  have hlayer' : N.getLayer (N.dist x + 1) ⊆ N.G.N1 x := by
    rw [hxd]
    exact hlayer
  exact no_first_connected_back_arc N hO hvL hvx hlayer'

/- Witness layer at depth `k` assembled from exact intra-layer degree `k`, forced forward
completeness, and interior Seymour. -/
theorem witnessLayer_of_exact_deg {k : Nat}
    (hk : N.G.NoBackAt N.root k)
    (hsize : N.size (k + 1) ≤ N.delta - k)
    (hexact : ∀ v ∈ N.getLayer k, N.layerOutDeg k v = k)
    (hintS : ∀ v ∈ N.getLayer k, N.IsInteriorSeymour k v) :
    N.IsWitnessLayer k := by
  intro v hv
  have heq := hexact v hv
  exact ⟨heq, N.forward_complete_of_intra_eq hk hsize hv heq, hintS v hv⟩

/-! ### Contraction and layer sizes -/

/-- A non-Seymour interior-Seymour vertex of `R_k`: its forward second neighbourhood is
strictly smaller than its forward first neighbourhood. -/
theorem exterior_second_lt_first {k : Nat}
    (hk : N.G.NoBackAt N.root k) (hk1 : N.G.NoBackAt N.root (k + 1))
    {v : α} (hv : v ∈ N.getLayer k) (hint : N.IsInteriorSeymour k v)
    (hns : N.G.cardN2 v < N.G.cardN1 v) :
    (N.G.N2 v ∩ (N.getLayer (k + 1) ∪ N.getLayer (k + 2))).card <
      (N.G.N1 v ∩ N.getLayer (k + 1)).card := by
  by_contra hle
  push_neg at hle
  have hS : N.G.IsSeymour v := seymour_of_split hk hk1 hv hint hle
  exact ((FiniteGraph.not_isSeymour_iff (G := N.G) v).2 hns) hS

/-- Contraction: a witness layer `k` of non-Seymour vertices forces `|R_{k+2}| < |R_{k+1}|`. -/
theorem size_add_two_lt_of_witness {k : Nat}
    (hk : N.G.NoBackAt N.root k) (hk1 : N.G.NoBackAt N.root (k + 1))
    (hns : ∀ v ∈ N.getLayer k, N.G.isNonSeymour v = true)
    (hW : N.IsWitnessLayer k) (hne : (N.getLayer k).Nonempty) :
    N.size (k + 2) < N.size (k + 1) := by
  obtain ⟨v, hv⟩ := hne
  obtain ⟨_, hfull, hint⟩ := hW v hv
  have hns' : N.G.cardN2 v < N.G.cardN1 v :=
    (isNonSeymour_iff (G := N.G) v).1 (hns v hv)
  have hfwd := N.exterior_second_lt_first hk hk1 hv hint hns'
  have hI : N.G.N1 v ∩ N.getLayer (k + 1) = N.getLayer (k + 1) :=
    Finset.inter_eq_right.2 hfull
  have hdis1 : Disjoint (N.getLayer k) (N.getLayer (k + 2)) := N.disjoint_getLayers (by omega)
  have hdis2 : Disjoint (N.getLayer (k + 1)) (N.getLayer (k + 2)) :=
    N.disjoint_getLayers (by omega)
  have hsub : N.getLayer (k + 2) ⊆ N.G.N2 v ∩ (N.getLayer (k + 1) ∪ N.getLayer (k + 2)) := by
    intro w hw
    refine Finset.mem_inter.2 ⟨?_, Finset.mem_union_right _ hw⟩
    obtain ⟨y, hy, hyw⟩ := Finset.mem_biUnion.1
      (layer_succ_subset_biUnion (G := N.G) N.root (k + 1) hw)
    have hvy : N.G.Adj v y := mem_N1.1 (hfull hy)
    have hyw' : N.G.Adj y w := mem_N1.1 hyw
    refine (mem_N2 (G := N.G)).2 ⟨⟨y, hvy, hyw'⟩, ?_, ?_⟩
    · intro h
      subst h
      exact Finset.disjoint_left.1 hdis1 hv hw
    · intro hvw
      rcases Finset.mem_union.1
        (N1_subset_layers (G := N.G) (s := N.root) (k := k) hk hv (mem_N1.2 hvw)) with h | h
      · exact Finset.disjoint_left.1 hdis1 h hw
      · exact Finset.disjoint_left.1 hdis2 h hw
  have hle := Finset.card_le_card hsub
  rw [hI] at hfwd
  dsimp [size]
  omega

/-- Lower bound from a witness layer: `d⁺(v) = k + |R_{k+1}| ≥ δ`. -/
theorem size_succ_ge_of_witness {k : Nat}
    (hk : N.G.NoBackAt N.root k)
    (hW : N.IsWitnessLayer k) (hne : (N.getLayer k).Nonempty) :
    N.delta - k ≤ N.size (k + 1) := by
  obtain ⟨v, hv⟩ := hne
  obtain ⟨hint, hfull, _⟩ := hW v hv
  have hdeg := N.delta_le v (N.getLayer_subset_vertices k hv)
  have hpart := N.card_N1_eq_inter_layer_add hk hv
  have hI : N.G.N1 v ∩ N.getLayer (k + 1) = N.getLayer (k + 1) :=
    Finset.inter_eq_right.2 hfull
  rw [hI] at hpart
  dsimp [layerOutDeg, size] at *
  omega

/-- Layer-size formula by induction for `m ≤ K`: `|R_{m+1}| = δ - m`. -/
theorem size_formula_of_witness {K : Nat}
    (hirr : ¬ N.G.Adj N.root N.root)
    (hb : ∀ j, j ≤ K + 1 → N.G.NoBackAt N.root j)
    (hns : ∀ j, j ≤ K → ∀ v ∈ N.getLayer j, N.G.isNonSeymour v = true)
    (hW : ∀ j, 1 ≤ j → j ≤ K → N.IsWitnessLayer j)
    (hKδ : K + 1 ≤ N.delta) :
    ∀ m, m ≤ K → N.size (m + 1) = N.delta - m := by
  have hW' : ∀ j, j ≤ K → N.IsWitnessLayer j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; exact N.isWitnessLayer_zero hirr
    · exact hW j h hj
  have key : ∀ m, m ≤ K → N.size (m + 1) = N.delta - m ∧ (N.getLayer m).Nonempty := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨by simpa using N.size_one hirr, ?_⟩
      rw [N.getLayer_zero]
      exact Finset.singleton_nonempty _
    | succ m ih =>
      intro hm
      obtain ⟨hsz, hne⟩ := ih (by omega)
      have hne' : (N.getLayer (m + 1)).Nonempty := by
        apply Finset.card_pos.1
        show 0 < N.size (m + 1)
        omega
      have hup : N.size (m + 1 + 1) < N.size (m + 1) :=
        N.size_add_two_lt_of_witness (hb m (by omega)) (hb (m + 1) (by omega))
          (hns m (by omega)) (hW' m (by omega)) hne
      have hlo : N.delta - (m + 1) ≤ N.size (m + 1 + 1) :=
        N.size_succ_ge_of_witness (hb (m + 1) (by omega)) (hW' (m + 1) hm) hne'
      exact ⟨by omega, hne'⟩
  intro m hm
  exact (key m hm).1

/-- Layer-size formula in index form: `|R_i| = δ - i + 1` for `1 ≤ i ≤ K + 1`. -/
theorem layer_size_formula_of_witness {K : Nat}
    (hirr : ¬ N.G.Adj N.root N.root)
    (hb : ∀ j, j ≤ K + 1 → N.G.NoBackAt N.root j)
    (hns : ∀ j, j ≤ K → ∀ v ∈ N.getLayer j, N.G.isNonSeymour v = true)
    (hW : ∀ j, 1 ≤ j → j ≤ K → N.IsWitnessLayer j)
    (hKδ : K + 1 ≤ N.delta) :
    ∀ i, 1 ≤ i → i ≤ K + 1 → N.size i = N.delta - i + 1 := by
  intro i hi1 hiK
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  have := N.size_formula_of_witness hirr hb hns hW hKδ m (by omega)
  omega

theorem layer_flow_balance {k : Nat} (hO : N.G.IsOriented)
    (hk : N.G.NoBackAt N.root k) (hne : (N.getLayer k).Nonempty) :
    2 * N.delta + 1 ≤ N.size k + 2 * N.size (k + 1) := by
  set R := N.getLayer k
  have hper : ∀ v ∈ R, N.delta ≤ (N.G.N1 v ∩ R).card + N.size (k + 1) := by
    intro v hv
    have hdeg := N.delta_le v (N.getLayer_subset_vertices k hv)
    have hpart := N.card_N1_eq_inter_layer_add hk hv
    have hfwd : (N.G.N1 v ∩ N.getLayer (k + 1)).card ≤ N.size (k + 1) :=
      Finset.card_le_card Finset.inter_subset_right
    dsimp [R]
    omega
  have hsum : R.card * N.delta ≤ ∑ v ∈ R, (N.G.N1 v ∩ R).card + R.card * N.size (k + 1) := by
    have h1 : ∑ v ∈ R, N.delta ≤ ∑ v ∈ R, ((N.G.N1 v ∩ R).card + N.size (k + 1)) :=
      Finset.sum_le_sum hper
    simpa [Finset.sum_add_distrib, Finset.sum_const, Nat.mul_comm] using h1
  have hcap : 2 * ∑ v ∈ R, (N.G.N1 v ∩ R).card ≤ R.card * R.card - R.card :=
    sum_outdeg_in_le hO (fun v hv => N.getLayer_subset_vertices k hv)
  have hn : 0 < R.card := Finset.card_pos.2 hne
  have hdd : R.card ≤ R.card * R.card := Nat.le_mul_self _
  have hcap := sum_outdeg_in_le hO (fun v hv => N.getLayer_subset_vertices k hv)
  have hdd : R.card ≤ R.card * R.card := Nat.le_mul_self _
  have hcap' : 2 * ∑ v ∈ R, (N.G.N1 v ∩ R).card + R.card ≤ R.card * R.card := by omega
  have hn : 0 < R.card := Finset.card_pos.2 hne
  have h2 : R.card * (2 * N.delta + 1) ≤ R.card * (R.card + 2 * N.size (k + 1)) := by
    nlinarith
  have h3 := Nat.le_of_mul_le_mul_left h2 hn
  dsimp [size, R] at *
  omega

/-- With `|R_k| ≤ δ - k + 1` and `|R_{k+1}| ≤ δ - k`, flow balance forces `3k ≤ δ`. -/
theorem three_mul_le_delta_of_flow {k : Nat} (hO : N.G.IsOriented)
    (hk : N.G.NoBackAt N.root k) (hne : (N.getLayer k).Nonempty)
    (_hkδ : k ≤ N.delta)
    (hsz : N.size k ≤ N.delta - k + 1) (hsz1 : N.size (k + 1) ≤ N.delta - k) :
    3 * k ≤ N.delta := by
  have := N.layer_flow_balance hO hk hne
  omega

/-- Arcs inside a layer (Prop 3.7): `2·int(G,ℓ) ≤ |R_ℓ|² - |R_ℓ|`. -/
theorem intBurden_cap_of_oriented (hO : N.G.IsOriented) (ℓ : Nat) :
    2 * N.intBurden ℓ ≤ (N.getLayer ℓ).card * (N.getLayer ℓ).card - (N.getLayer ℓ).card :=
  sum_outdeg_in_le hO (fun v hv => N.getLayer_subset_vertices ℓ hv)

/-- Final layer `L` is closed under out-neighbors when `R_{L+1} = ∅` and there are no back arcs. -/
lemma outNbrs_subset_last_layer {L : Nat}
    (hL : N.G.NoBackAt N.root L)
    (hempty : N.getLayer (L + 1) = ∅)
    {x : α} (hx : x ∈ N.getLayer L) :
    N.G.N1 x ⊆ N.getLayer L := by
  have hsub := N1_subset_layers (G := N.G) (s := N.root) (k := L) hL hx
  have hempty' : N.G.layer N.root (L + 1) = ∅ := by
    simpa [getLayer] using hempty
  dsimp [getLayer] at hsub ⊢
  simpa [hempty'] using hsub

/-- Any Seymour vertex on a layer with exact degree regularity `= δ` satisfies `δ ≤ cardN2 v`. -/
theorem delta_le_cardN2_of_regular_seymour {L : Nat}
    (hreg : ∀ v ∈ N.getLayer L, N.G.cardN1 v = N.delta)
    {v : α} (hv : v ∈ N.getLayer L) (hS : N.G.IsSeymour v) :
    N.delta ≤ N.G.cardN2 v := by
  have hdeg : N.G.cardN1 v = N.delta := hreg v hv
  unfold FiniteGraph.IsSeymour at hS
  omega

/-- A Seymour vertex on the final layer contradicts every vertex of a counterexample being
non-Seymour. -/
theorem false_of_last_layer_seymour (hC : N.IsCounterexample) {L : Nat}
    (hex_seymour : ∃ v ∈ N.getLayer L, N.G.IsSeymour v) :
    False := by
  obtain ⟨v, hv, hS⟩ := hex_seymour
  have hv_mem : v ∈ N.G.vertices := N.getLayer_subset_vertices L hv
  have hns := (FiniteGraph.not_isSeymour_iff (G := N.G) v).2
    ((FiniteGraph.isNonSeymour_iff (G := N.G) v).1 (hC.2.2 v hv_mem))
  exact hns hS

/-- At the `δ / 3` threshold: if the forced-Seymour implication is available and the layers
do not shrink, a counterexample is contradicted.  (The implication's conclusion is itself
"some vertex is Seymour"; see the status note at the top of the file.) -/
theorem seymour_at_third_threshold (hC : N.IsCounterexample) {k : Nat}
    (h_no_shrink : ¬ N.size (k + 1) < N.size k)
    (h_forced_seymour : ¬ N.size (k + 1) < N.size k → ∃ v ∈ N.G.vertices, N.G.IsSeymour v) :
    False := by
  obtain ⟨v, hv, hS⟩ := h_forced_seymour h_no_shrink
  have hns := (FiniteGraph.not_isSeymour_iff (G := N.G) v).2
    ((FiniteGraph.isNonSeymour_iff (G := N.G) v).1 (hC.2.2 v hv))
  exact hns hS

theorem false_of_counterexample (hC : N.IsCounterexample)
    (h_third_squeeze :
      ∃ k, ¬ N.size (k + 1) < N.size k ∧
        (¬ N.size (k + 1) < N.size k → ∃ v ∈ N.G.vertices, N.G.IsSeymour v)) :
    False := by
  obtain ⟨k, h_no_shrink, h_forced⟩ := h_third_squeeze
  exact N.seymour_at_third_threshold hC h_no_shrink h_forced

/-! ### Layer metrics and minimum counterexamples -/

lemma layerMetric_lt_iff {M N : NEGraph α} {ℓ : Nat} :
    M.layerMetric ℓ < N.layerMetric ℓ ↔
      M.intBurden ℓ < N.intBurden ℓ ∨
      (M.intBurden ℓ = N.intBurden ℓ ∧
        (M.degBurden ℓ < N.degBurden ℓ ∨
        (M.degBurden ℓ = N.degBurden ℓ ∧
          (M.outDispersion ℓ < N.outDispersion ℓ ∨
          (M.outDispersion ℓ = N.outDispersion ℓ ∧ M.outExcess ℓ < N.outExcess ℓ))))) := by
  simp [layerMetric, Prod.Lex.lt_iff]

theorem thm_3_8_case1 {M : NEGraph α} (hMc : M.IsCounterexample) (ℓ₀ : Nat)
    (hprev : ∀ j, j < ℓ₀ → M.layerMetric j = N.layerMetric j)
    (hint : M.intBurden ℓ₀ < N.intBurden ℓ₀) :
    ¬ N.IsMinimumCounterexample :=
  N.not_mce_of_profile_lt hMc ℓ₀ hprev (layerMetric_lt_iff.2 (Or.inl hint))

theorem thm_3_8_case2 {M : NEGraph α} (hMc : M.IsCounterexample) (ℓ₀ : Nat)
    (hprev : ∀ j, j < ℓ₀ → M.layerMetric j = N.layerMetric j)
    (hint : M.intBurden ℓ₀ = N.intBurden ℓ₀)
    (hbd : M.degBurden ℓ₀ < N.degBurden ℓ₀ ∨
      (M.degBurden ℓ₀ = N.degBurden ℓ₀ ∧ M.outDispersion ℓ₀ < N.outDispersion ℓ₀)) :
    ¬ N.IsMinimumCounterexample := by
  refine N.not_mce_of_profile_lt hMc ℓ₀ hprev (layerMetric_lt_iff.2 (Or.inr ⟨hint, ?_⟩))
  rcases hbd with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, Or.inl h2⟩

theorem thm_3_8_case3 {M : NEGraph α} (hMc : M.IsCounterexample) (ℓ₀ : Nat)
    (hprev : ∀ j, j < ℓ₀ → M.layerMetric j = N.layerMetric j)
    (hint : M.intBurden ℓ₀ = N.intBurden ℓ₀) (hbur : M.degBurden ℓ₀ = N.degBurden ℓ₀)
    (hdisp : M.outDispersion ℓ₀ = N.outDispersion ℓ₀)
    (hexc : M.outExcess ℓ₀ < N.outExcess ℓ₀) :
    ¬ N.IsMinimumCounterexample :=
  N.not_mce_of_profile_lt hMc ℓ₀ hprev
    (layerMetric_lt_iff.2 (Or.inr ⟨hint, Or.inr ⟨hbur, Or.inr ⟨hdisp, hexc⟩⟩⟩))

lemma layerMetric_eq_of_regular_layer (W : NEGraph α) (k s : Nat)
    (hout_eq : ∀ v ∈ W.getLayer k, W.layerOutDeg k v = s)
    (hin_eq : ∀ v ∈ W.getLayer k, W.layerInDeg k v = s)
    (hcard_le : ∀ v ∈ W.getLayer k, W.G.cardN1 v ≤ W.delta) :
    W.layerMetric k =
      toLex ((W.getLayer k).card * s, toLex (0, toLex (0, 0))) := by
  have hint_eq : W.intBurden k = (W.getLayer k).card * s := by
    simp [NEGraph.intBurden, Finset.sum_congr rfl hout_eq, Nat.mul_comm]
  have hbur_eq : W.degBurden k = 0 := by
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun v hv => ?_)
    simp [hout_eq v hv, hin_eq v hv]
  have hdisp_eq : W.outDispersion k = 0 := by
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun p hp => ?_)
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    simp [hout_eq p.1 hp1, hout_eq p.2 hp2]
  have hexc_eq : W.outExcess k = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    have := hcard_le v hv
    omega
  simp [NEGraph.layerMetric, hint_eq, hbur_eq, hdisp_eq, hexc_eq]

theorem witness_optimal_at_layer
    (C : NEGraph α) (_hC : C.IsCounterexample)
    (k s : Nat)
    (_hprev_ns : ∀ j, 1 ≤ j → j < k → ∀ v ∈ C.getLayer j, C.G.isNonSeymour v = true)
    (W : NEGraph α) (_hW : W.IsCounterexample)
    (hout_eq : ∀ v ∈ W.getLayer k, W.layerOutDeg k v = s)
    (hin_eq : ∀ v ∈ W.getLayer k, W.layerInDeg k v = s)
    (hcard_le : ∀ v ∈ W.getLayer k, W.G.cardN1 v ≤ W.delta)
    (hburden_le : (W.getLayer k).card * s ≤ C.intBurden k) :
    W.layerMetric k ≤ C.layerMetric k := by
  rw [layerMetric_eq_of_regular_layer W k s hout_eq hin_eq hcard_le]
  rcases Nat.lt_or_eq_of_le hburden_le with hlt | heq
  · exact le_of_lt (lex_lt_of_fst_lt hlt)
  · simp [NEGraph.layerMetric, Prod.Lex.le_iff, heq]; omega

/-! ### Arithmetic consequences for layer sizes -/

theorem layers_collapse_pred_N (hδ : 2 ≤ N.delta)
    (hsize : ∀ i, 1 ≤ i → i ≤ N.delta → N.size i ≤ N.delta - i + 1)
    (hne : ∀ i, 1 ≤ i → i ≤ N.delta → 0 < N.size i)
    (hcap : ∀ i, 1 ≤ i → i ≤ N.delta →
      2 * (N.size i * (i - 1)) ≤ N.size i * N.size i - N.size i) :
    False :=
  layers_collapse_pred N.delta hδ N.size hsize hne hcap

/-- With only `ShrinksLE` (all the HTML proves), layer sizes are bounded above. -/
theorem layer_size_le_of_shrinksLE (hirr : ¬ N.G.Adj N.root N.root) (hs : N.ShrinksLE)
    (m : Nat) : N.size (m + 2) ≤ N.delta - (m + 1) :=
  layer_bound_of_step N.size N.delta (N.size_one hirr) hs m

/-- Upper bound `|R_i| ≤ δ - i + 1` from `ShrinksLE` (HTML Lemma 3.3(1)). -/
theorem size_le_of_shrinksLE (hirr : ¬ N.G.Adj N.root N.root) (hs : N.ShrinksLE)
    (i : Nat) (hi : 1 ≤ i) : N.size i ≤ N.delta - i + 1 := by
  rcases Nat.lt_or_ge i 2 with h | h
  · have hi1 : i = 1 := by omega
    subst hi1
    rw [N.size_one hirr]
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
    have := N.layer_size_le_of_shrinksLE hirr hs m
    omega

/-! ### Interior degree bounds -/

/-- When a vertex `v ∈ R_k` has no back arcs, at most `|R_{k+1}|` forward out-neighbors,
and `|R_{k+1}|` shrinks below `δ - k` (or `v` hits the `δ` bound directly), its
interior degree in `R_k` is bounded below by `δ - |R_{k+1}|`. -/
theorem interior_ge_delta_sub_succ {k : Nat}
    (hk : N.G.NoBackAt N.root k)
    {v : α} (hv : v ∈ N.getLayer k) :
    N.delta - N.size (k + 1) ≤ N.layerOutDeg k v := by
  have hdeg := N.delta_le v (N.getLayer_subset_vertices k hv)
  have hpart := N.card_N1_eq_inter_layer_add hk hv
  have hfwd : (N.G.N1 v ∩ N.getLayer (k + 1)).card ≤ N.size (k + 1) :=
    Finset.card_le_card Finset.inter_subset_right
  dsimp [layerOutDeg, size, FiniteGraph.cardN1] at *
  omega

/-- Key `interior_bound_equals_delta` lemma: if `v ∈ R_k` has `cardN1 v = δ`, no back
arcs at layer `k`, and `|R_{k+1}| = 0` (the layer is closed/terminal), then `v`'s
interior out-degree inside `R_k` equals `δ`. More generally, whenever `|R_{k+1}| = δ - k`
and `layerOutDeg k v = k`, `N1 v` splits cleanly into `k` intra-layer and `δ - k` forward arcs. -/
theorem interior_bound_equals_delta_of_closed {k : Nat}
    (hk : N.G.NoBackAt N.root k)
    (hdeg_eq : ∀ v ∈ N.getLayer k, N.G.cardN1 v = N.delta)
    (hclosed : N.size (k + 1) = 0)
    {v : α} (hv : v ∈ N.getLayer k) :
    N.layerOutDeg k v = N.delta := by
  have hpart := N.card_N1_eq_inter_layer_add hk hv
  have hfwd_zero : (N.G.N1 v ∩ N.getLayer (k + 1)).card = 0 := by
    have hle : (N.G.N1 v ∩ N.getLayer (k + 1)).card ≤ N.size (k + 1) :=
      Finset.card_le_card Finset.inter_subset_right
    dsimp [size] at hle hclosed
    omega
  have hcard := hdeg_eq v hv
  dsimp [layerOutDeg, FiniteGraph.cardN1] at *
  omega

/-- If `v ∈ N.getLayer k` has `N.layerOutDeg k v = N.delta` by witness definition,
then `N.getLayer k` must contain at least `N.delta + 1` vertices (since `v` cannot
be an out-neighbor of itself in an oriented graph). -/
lemma layer_card_gt_delta_of_interior_eq_delta
    (hO : N.G.IsOriented) {k : Nat} {v : α}
    (hv : v ∈ N.getLayer k) (hdeg : N.layerOutDeg k v = N.delta) :
    N.delta < (N.getLayer k).card := by
  have hsub : N.G.N1 v ∩ N.getLayer k ⊆ (N.getLayer k).erase v := by
    intro w hw
    obtain ⟨hw1, hwL⟩ := Finset.mem_inter.1 hw
    refine Finset.mem_erase.2 ⟨?_, hwL⟩
    rintro rfl
    exact hO.1 _ (N.getLayer_subset_vertices k hwL) ((FiniteGraph.mem_N1).1 hw1)
  have hcard_le : ((N.getLayer k).erase v).card < (N.getLayer k).card :=
    Finset.card_erase_lt_of_mem hv
  have hle : N.layerOutDeg k v ≤ ((N.getLayer k).erase v).card := by
    dsimp [layerOutDeg]
    exact Finset.card_le_card hsub
  omega


/-! ### Forward Seymour and the squeeze -/

/-- A vertex `u ∈ R_k` is *forward Seymour* if its forward second-neighborhood in
`R_{k+1} ∪ R_{k+2}` is at least as large as its forward first-neighborhood in `R_{k+1}`. -/
def IsForwardSeymour (k : Nat) (u : α) : Prop :=
  (N.G.N1 u ∩ N.getLayer (k + 1)).card ≤
    (N.G.N2 u ∩ (N.getLayer (k + 1) ∪ N.getLayer (k + 2))).card

/-- Splitting the Seymour condition (no-back-arc version): if `u ∈ R_k` has no back
arcs from `u` or from `u`'s out-neighbors, then `N1 u` decomposes into `R_k` and
`R_{k+1}`, `N2 u` stays inside `R_k ∪ R_{k+1} ∪ R_{k+2}`, and combining interior
Seymour (`|N1 u ∩ R_k| ≤ |N2 u ∩ R_k|`) with forward Seymour (`IsForwardSeymour k u`)
forces `u` to be a Seymour vertex. -/
theorem seymour_of_interior_and_forward {k : Nat} {u : α}
    (hu : u ∈ N.getLayer k)
    (hN1_sub : N.G.N1 u ⊆ N.getLayer k ∪ N.getLayer (k + 1))
    (hN2_sub : N.G.N2 u ⊆ N.getLayer k ∪ N.getLayer (k + 1) ∪ N.getLayer (k + 2))
    (h_int : (N.G.N1 u ∩ N.getLayer k).card ≤ (N.G.N2 u ∩ N.getLayer k).card)
    (h_fwd : N.IsForwardSeymour k u) :
    N.G.IsSeymour u := by
  have hdisj_12 : Disjoint (N.getLayer k) (N.getLayer (k + 1)) :=
    N.disjoint_getLayers (by omega)
  have hdisj_23 : Disjoint (N.getLayer (k + 1)) (N.getLayer (k + 2)) :=
    N.disjoint_getLayers (by omega)
  have hdisj_13 : Disjoint (N.getLayer k) (N.getLayer (k + 2)) :=
    N.disjoint_getLayers (by omega)

  -- 1. First out-neighborhood decomposition: `N1 u = (N1 u ∩ R_k) ⊔ (N1 u ∩ R_{k+1})`
  have hN1_eq : N.G.N1 u = (N.G.N1 u ∩ N.getLayer k) ∪ (N.G.N1 u ∩ N.getLayer (k + 1)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      have hmem := hN1_sub hx
      rcases Finset.mem_union.1 hmem with hLk | hLk1
      · exact Or.inl ⟨hx, hLk⟩
      · exact Or.inr ⟨hx, hLk1⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx

  have hN1_disj : Disjoint (N.G.N1 u ∩ N.getLayer k) (N.G.N1 u ∩ N.getLayer (k + 1)) :=
    hdisj_12.mono Finset.inter_subset_right Finset.inter_subset_right

  have hcard1 : N.G.cardN1 u =
      (N.G.N1 u ∩ N.getLayer k).card + (N.G.N1 u ∩ N.getLayer (k + 1)).card := by
    dsimp [FiniteGraph.cardN1]
    conv_lhs => rw [hN1_eq]
    exact Finset.card_union_of_disjoint hN1_disj

  -- 2. Second out-neighborhood upper bound: `N2 u` is covered by `R_k ∪ (R_{k+1} ∪ R_{k+2})`
  have hN2_cov : N.G.N2 u ⊆
      (N.G.N2 u ∩ N.getLayer k) ∪
        (N.G.N2 u ∩ (N.getLayer (k + 1) ∪ N.getLayer (k + 2))) := by
    intro z hz
    have hmem := hN2_sub hz
    simp only [Finset.mem_union] at hmem ⊢
    rcases hmem with (hLk | hLk1) | hLk2
    · exact Or.inl (Finset.mem_inter.2 ⟨hz, hLk⟩)
    · exact Or.inr (Finset.mem_inter.2 ⟨hz, Finset.mem_union.2 (Or.inl hLk1)⟩)
    · exact Or.inr (Finset.mem_inter.2 ⟨hz, Finset.mem_union.2 (Or.inr hLk2)⟩)

  have hN2_disj : Disjoint (N.G.N2 u ∩ N.getLayer k)
      (N.G.N2 u ∩ (N.getLayer (k + 1) ∪ N.getLayer (k + 2))) := by
    rw [Finset.disjoint_left]
    intro z hzL hzR
    obtain ⟨_, hz1⟩ := Finset.mem_inter.1 hzL
    obtain ⟨_, hz23⟩ := Finset.mem_inter.1 hzR
    rcases Finset.mem_union.1 hz23 with hz2 | hz3
    · exact Finset.disjoint_left.1 hdisj_12 hz1 hz2
    · exact Finset.disjoint_left.1 hdisj_13 hz1 hz3

  have hcard2 :
      (N.G.N2 u ∩ N.getLayer k).card +
        (N.G.N2 u ∩ (N.getLayer (k + 1) ∪ N.getLayer (k + 2))).card ≤
          N.G.cardN2 u := by
    dsimp [FiniteGraph.cardN2]
    have hunion :
        (N.G.N2 u ∩ N.getLayer k) ∪
          (N.G.N2 u ∩ (N.getLayer (k + 1) ∪ N.getLayer (k + 2))) ⊆ N.G.N2 u := by
      intro z hz
      rcases Finset.mem_union.1 hz with h | h <;> exact (Finset.mem_inter.1 h).1
    rw [← Finset.card_union_of_disjoint hN2_disj]
    exact Finset.card_le_card hunion

  -- 3. Combine the two inequalities
  unfold IsForwardSeymour at h_fwd
  unfold FiniteGraph.IsSeymour
  omega

/-- Contrapositive for a non-Seymour vertex `u ∈ R_k`: interior Seymour plus the layer
bounds forces `¬ IsForwardSeymour k u`. -/
theorem not_forwardSeymour_of_nonSeymour {k : Nat} {u : α}
    (hu : u ∈ N.getLayer k)
    (hN1_sub : N.G.N1 u ⊆ N.getLayer k ∪ N.getLayer (k + 1))
    (hN2_sub : N.G.N2 u ⊆ N.getLayer k ∪ N.getLayer (k + 1) ∪ N.getLayer (k + 2))
    (h_int : (N.G.N1 u ∩ N.getLayer k).card ≤ (N.G.N2 u ∩ N.getLayer k).card)
    (hns : ¬ N.G.IsSeymour u) :
    ¬ N.IsForwardSeymour k u := by
  intro h_fwd
  exact hns (N.seymour_of_interior_and_forward hu hN1_sub hN2_sub h_int h_fwd)

/-- (added) In a counterexample, every vertex is non-Seymour, so no interior-Seymour vertex
of `R_k` (with the layer bounds) is forward Seymour. -/
theorem not_forwardSeymour_of_counterexample (hC : N.IsCounterexample) {k : Nat} {u : α}
    (hu : u ∈ N.getLayer k)
    (hN1_sub : N.G.N1 u ⊆ N.getLayer k ∪ N.getLayer (k + 1))
    (hN2_sub : N.G.N2 u ⊆ N.getLayer k ∪ N.getLayer (k + 1) ∪ N.getLayer (k + 2))
    (h_int : N.IsInteriorSeymour k u) :
    ¬ N.IsForwardSeymour k u := by
  have hv : u ∈ N.G.vertices := N.getLayer_subset_vertices k hu
  have hns : ¬ N.G.IsSeymour u :=
    (FiniteGraph.not_isSeymour_iff (G := N.G) u).2
      ((FiniteGraph.isNonSeymour_iff (G := N.G) u).1 (hC.2.2 u hv))
  exact N.not_forwardSeymour_of_nonSeymour hu hN1_sub hN2_sub h_int hns

theorem squeeze_at_third_of_counterexample (hC : N.IsCounterexample) {k : Nat}
    (hN1_sub : ∀ x ∈ N.getLayer k, N.G.N1 x ⊆ N.getLayer k ∪ N.getLayer (k + 1))
    (hN2_sub : ∀ x ∈ N.getLayer k,
      N.G.N2 x ⊆ N.getLayer k ∪ N.getLayer (k + 1) ∪ N.getLayer (k + 2))
    (h_int : ∀ x ∈ N.getLayer k, N.IsInteriorSeymour k x)
    (h_no_fwd_at_third :
      (∀ x ∈ N.getLayer k, ¬ N.IsForwardSeymour k x) →
        ∃ w ∈ N.G.vertices, N.G.IsSeymour w) :
    ∃ w ∈ N.G.vertices, N.G.IsSeymour w := by
  apply h_no_fwd_at_third
  intro x hx
  exact N.not_forwardSeymour_of_counterexample hC hx
    (hN1_sub x hx) (hN2_sub x hx) (h_int x hx)


/-- Contradiction from `squeeze_at_third_of_counterexample`: any Seymour vertex `w`
obtained at the `δ / 3` threshold contradicts `hC : N.IsCounterexample`. -/
theorem false_of_squeeze_at_third (hC : N.IsCounterexample) {k : Nat}
    (hN1_sub : ∀ x ∈ N.getLayer k, N.G.N1 x ⊆ N.getLayer k ∪ N.getLayer (k + 1))
    (hN2_sub : ∀ x ∈ N.getLayer k,
      N.G.N2 x ⊆ N.getLayer k ∪ N.getLayer (k + 1) ∪ N.getLayer (k + 2))
    (h_int : ∀ x ∈ N.getLayer k, N.IsInteriorSeymour k x)
    (h_no_fwd_at_third :
      (∀ x ∈ N.getLayer k, ¬ N.IsForwardSeymour k x) →
        ∃ w ∈ N.G.vertices, N.G.IsSeymour w) :
    False := by
  obtain ⟨w, hw, hS⟩ :=
    N.squeeze_at_third_of_counterexample hC hN1_sub hN2_sub h_int h_no_fwd_at_third
  have hlt : N.G.cardN2 w < N.G.cardN1 w := by
    have hns0 := of_decide_eq_true (hC.2.2 w hw)
    simpa [FiniteGraph.isNonSeymour] using hns0
  dsimp [FiniteGraph.IsSeymour] at hS
  omega

/-! ### Groundkeeping corollaries along the witness + no-back-arc chain -/

/-- 1a. Out-degree regularity at a witness layer: if `R_k` has no back arcs, is a witness
    layer, and `|R_{k+1}| = δ - k`, then every `v ∈ R_k` has exact out-degree `d⁺(v) = δ`. -/
theorem cardN1_eq_delta_of_witness {k : Nat}
    (hk : N.G.NoBackAt N.root k)
    (hkδ : k ≤ N.delta)
    (hsz1 : N.size (k + 1) = N.delta - k)
    (hW : N.IsWitnessLayer k)
    {v : α} (hv : v ∈ N.getLayer k) :
    N.G.cardN1 v = N.delta := by
  obtain ⟨hint, hfull, _⟩ := hW v hv
  have hpart := N.card_N1_eq_inter_layer_add hk hv
  have hI : N.G.N1 v ∩ N.getLayer (k + 1) = N.getLayer (k + 1) :=
    Finset.inter_eq_right.2 hfull
  rw [hI] at hpart
  dsimp [layerOutDeg, size] at hint hsz1
  omega

/-- 1b. Overall out-degree regularity up to `K`: every vertex in layers `0 .. K`
    has out-degree equal to `δ`. -/
theorem regular_up_to_witness {K : Nat}
    (hirr : ¬ N.G.Adj N.root N.root)
    (hb : ∀ j, j ≤ K + 1 → N.G.NoBackAt N.root j)
    (hns : ∀ j, j ≤ K → ∀ v ∈ N.getLayer j, N.G.isNonSeymour v = true)
    (hW : ∀ j, 1 ≤ j → j ≤ K → N.IsWitnessLayer j)
    (hKδ : K + 1 ≤ N.delta) :
    ∀ j, j ≤ K → ∀ v ∈ N.getLayer j, N.G.cardN1 v = N.delta := by
  intro j hj v hv
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · rw [N.getLayer_zero, Finset.mem_singleton] at hv
    subst hv
    rfl
  · have hsz1 : N.size (j + 1) = N.delta - j :=
      N.size_formula_of_witness hirr hb hns hW hKδ j hj
    exact N.cardN1_eq_delta_of_witness (hb j (by omega)) (by omega) hsz1 (hW j hj_pos hj) hv

/-- 2a. All nodes from `R_{k-1}` are parents of all nodes in `R_k`: for `1 ≤ k`,
    every `u ∈ R_{k-1}` has a directed arc `u → v` to every `v ∈ R_k`. -/
theorem all_prev_layer_parents {k : Nat} (hk : 1 ≤ k)
    (hW_prev : N.IsWitnessLayer (k - 1))
    {u v : α} (hu : u ∈ N.getLayer (k - 1)) (hv : v ∈ N.getLayer k) :
    N.G.Adj u v := by
  obtain ⟨_, hfull, _⟩ := hW_prev u hu
  have hk_eq : k - 1 + 1 = k := by omega
  rw [hk_eq] at hfull
  exact FiniteGraph.mem_N1.1 (hfull hv)

/-- 2b. Set-level form: for `1 ≤ k`, every `u ∈ R_{k-1}` dominates `R_k` (`R_k ⊆ N⁺(u)`). -/
theorem prev_layer_dominates_layer {k : Nat} (hk : 1 ≤ k)
    (hW_prev : N.IsWitnessLayer (k - 1))
    {u : α} (hu : u ∈ N.getLayer (k - 1)) :
    N.getLayer k ⊆ N.G.N1 u := by
  intro v hv
  exact FiniteGraph.mem_N1.2 (N.all_prev_layer_parents hk hW_prev hu hv)


/-- 3b. Exact intra-layer arc burden on a witness layer: `intBurden k = |R_k| * k`. -/
theorem intBurden_eq_of_witness {k : Nat} (hW : N.IsWitnessLayer k) :
    N.intBurden k = (N.getLayer k).card * k := by
  unfold intBurden
  have hcongr : ∀ v ∈ N.getLayer k, N.layerOutDeg k v = k := fun v hv => (hW v hv).1
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]

end NEGraph
/-! ## BFS arborescence -/

section BFSArborescence
variable {α : Type} [LinearOrder α] (N : NEGraph α)

/-- (added) A vertex lying in layer `n ≤ |V|` has `distOpt = some n` (layers are pairwise
disjoint, so the first layer found by `find?` must be `n`). -/
lemma distOpt_eq_some_of_mem {v : α} {n : Nat} (hv : v ∈ N.getLayer n)
    (hn : n < N.G.vertices.card + 1) : N.distOpt v = some n := by
  unfold NEGraph.distOpt
  have hmem : n ∈ List.range (N.G.vertices.card + 1) := List.mem_range.2 hn
  generalize hp : (fun m => decide (v ∈ N.getLayer m)) = p
  have hp_spec : ∀ m, p m = true → v ∈ N.getLayer m := by
    subst hp
    intro m hm
    exact of_decide_eq_true hm
  cases h : (List.range (N.G.vertices.card + 1)).find? p with
  | none =>
    exfalso
    have := List.find?_eq_none.1 h n hmem
    subst hp
    simp [hv] at this
  | some m =>
    have hm : v ∈ N.getLayer m := hp_spec m (List.find?_some h)
    have hmn : m = n := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact Finset.disjoint_left.1 (N.disjoint_getLayers hlt) hm hv
      · exact Finset.disjoint_left.1 (N.disjoint_getLayers hgt) hv hm
    rw [hmn]


/-- BFS-Lex parent of `x`: for `x ∈ getLayer (m + 1)`, the smallest `p ∈ getLayer m`
with `N.G.Adj p x` (and `none` for `m = 0` or unreachable vertices). -/
def bfsParent (x : α) : Option α :=
  match N.dist x with
  | 0 => none
  | m + 1 =>
    let preds := (N.getLayer m).filter fun p => N.G.Adj p x
    if h : preds.Nonempty then some (preds.min' h) else none

/-- `y` is an ancestor of `x` in `T_BFS` (iterated `bfsParent` in `t` steps). -/
inductive IsBFSAncestor : α → α → Prop
  | refl (x : α) : IsBFSAncestor x x
  | step {x p y : α} : bfsParent N x = some p → IsBFSAncestor p y → IsBFSAncestor x y


/-- Revised Def (Connected vs. Disconnected back arc via `T_BFS` ancestry):
a back arc `x → y` (`y ∈ getSeen (dist x)`) is connected iff `y` is an ancestor of `x`
in `T_BFS`, and disconnected otherwise. -/
def IsConnectedBackArc (x y : α) : Prop :=
  N.G.Adj x y ∧ y ∈ N.getSeen (N.dist x) ∧ IsBFSAncestor N x y

def IsDisconnectedBackArc (x y : α) : Prop :=
  N.G.Adj x y ∧ y ∈ N.getSeen (N.dist x) ∧ ¬ IsBFSAncestor N x y

/-- For an ancestor `y` of `x` in `T_BFS` with `y ≠ x`, there is a directed path `y →⁺ x`
in `N.G`, so in an oriented graph `x → y` cannot occur when `dist x = dist y + 1`
(no 2-cycles), forcing `dist y + 2 ≤ dist x`. -/
lemma bfsParent_adj {x p : α} (hp : bfsParent N x = some p) : N.G.Adj p x := by
  unfold bfsParent at hp
  cases hd : N.dist x with
  | zero => simp [hd] at hp
  | succ m =>
    simp only [hd] at hp
    split_ifs at hp with hne
    injection hp with hEq
    subst hEq
    exact (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2

lemma bfsParent_dist {x p : α} (hp : bfsParent N x = some p)
    (hreach : ∃ n, N.distOpt x = some n) :
    N.dist p + 1 = N.dist x := by
  obtain ⟨n, hn⟩ := hreach
  have hdx : N.dist x = n := N.dist_eq_of_distOpt hn
  unfold bfsParent at hp
  rw [hdx] at hp
  cases n with
  | zero => simp at hp
  | succ m =>
    simp only at hp
    split_ifs at hp with hne
    injection hp with hEq
    have hp_layer : p ∈ N.getLayer m := by
      rw [← hEq]
      exact (Finset.mem_filter.1 (Finset.min'_mem _ hne)).1
    have hm_lt : m < N.G.vertices.card + 1 := by
      have := List.mem_range.1 (List.mem_of_find?_eq_some hn)
      omega
    have hopt_p : N.distOpt p = some m := distOpt_eq_some_of_mem N hp_layer hm_lt
    rw [N.dist_eq_of_distOpt hopt_p, hdx]
end BFSArborescence

/-! ## Graph level order and the diamond identity -/

section GraphLevelOrder
variable {α : Type} [LinearOrder α]

/-- Graph Level Order (GLO): for each vertex `v` in `G.vertices.sort (· ≤ ·)`,
the `≤`-sorted list of out-neighbors `G.N1 v`. -/
def glo (G : FiniteGraph α) : List (α × List α) :=
  (G.vertices.sort (· ≤ ·)).map fun v => (v, (G.N1 v).sort (· ≤ ·))

/-- Reconstruct a `FiniteGraph α` from a vertex set `V` and a neighborhood map `N : α → Finset α`. -/
def graphOfOutNbrs (V : Finset α) (N : α → Finset α)
    (hsub : ∀ v ∈ V, N v ⊆ V) : FiniteGraph α where
  vertices := V
  edges := V.biUnion fun v => (N v).image fun w => (v, w)
  edge_valid := by
    intro e he
    obtain ⟨v, hv, he'⟩ := Finset.mem_biUnion.1 he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 he'
    exact ⟨hv, hsub v hv hw⟩

lemma adj_graphOfOutNbrs {V : Finset α} {N : α → Finset α}
    (hsub : ∀ v ∈ V, N v ⊆ V) {u v : α} :
    (graphOfOutNbrs V N hsub).Adj u v ↔ u ∈ V ∧ v ∈ N u := by
  simp [graphOfOutNbrs, FiniteGraph.Adj]

/-- Orientation characterization in GLO coordinates:
`graphOfOutNbrs V N` is oriented iff no vertex is in its own block (`v ∉ N v`)
and no pair appears mutually (`w ∈ N v → v ∉ N w`). -/
theorem oriented_graphOfOutNbrs_iff {V : Finset α} {N : α → Finset α}
    (hsub : ∀ v ∈ V, N v ⊆ V) :
    (graphOfOutNbrs V N hsub).IsOriented ↔
      (∀ v ∈ V, v ∉ N v) ∧ (∀ v ∈ V, ∀ w ∈ N v, v ∉ N w) := by
  constructor
  · rintro ⟨hirr, hanti⟩
    refine ⟨fun v hv hvv => hirr v hv ((adj_graphOfOutNbrs hsub).2 ⟨hv, hvv⟩), ?_⟩
    intro v hv w hw hvw
    have huv := (adj_graphOfOutNbrs hsub).2 ⟨hv, hw⟩
    have hvu := (adj_graphOfOutNbrs hsub).2 ⟨hsub v hv hw, hvw⟩
    have heq := hanti v w huv hvu
    subst heq
    exact hirr v hv huv
  · rintro ⟨hirr, hasym⟩
    refine ⟨?_, ?_⟩
    · intro v hv hadj
      exact hirr v hv ((adj_graphOfOutNbrs hsub).1 hadj).2
    · intro u v huv hvu
      obtain ⟨hu, hvw⟩ := (adj_graphOfOutNbrs hsub).1 huv
      obtain ⟨_, huw⟩ := (adj_graphOfOutNbrs hsub).1 hvu
      exact False.elim (hasym u hu v hvw huw)

/-- Round-trip bijection: reconstructing from `G.N1` recovers `G` identically. -/
theorem graphOfOutNbrs_N1_eq (G : FiniteGraph α) :
    graphOfOutNbrs G.vertices G.N1 (fun x _ w hw_mem => G.N1_subset_vertices hw_mem) = G := by
  cases G with
  | mk V E hE =>
    simp only [graphOfOutNbrs, FiniteGraph.mk.injEq, true_and]
    ext ⟨u, v⟩
    simp only [Finset.mem_biUnion, Finset.mem_image, FiniteGraph.mem_N1, FiniteGraph.Adj]
    constructor
    · rintro ⟨a, _, b, hab, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      exact hab
    · intro huv
      exact ⟨u, (hE (u, v) huv).1, v, huv, rfl⟩

/-- Diamond multiplicity `m_u(z)`: number of middle vertices `w ∈ N⁺(u)` with `w → z`. -/
def diamondMult (G : FiniteGraph α) (u z : α) : Nat :=
  ((G.N1 u).filter fun w => G.Adj w z).card

/-- Total Seymour diamond overlap `Ov₂(u) = ∑_{z ∈ N⁺⁺(u)} (m_u(z) - 1)`. -/
def ov2 (G : FiniteGraph α) (u : α) : Nat :=
  (G.N2 u).sum fun z => G.diamondMult u z - 1

/-- Exact Lemma 3.5 / Diamond Resolution Identity:
`|N⁺⁺(u)| + Ov₂(u) = ∑_{w ∈ N⁺(u)} (|N⁺(w)| - |N⁺(w) ∩ B₁(u)|)`. -/
theorem cardN2_add_ov2_eq_sum (G : FiniteGraph α) (u : α) :
    (G.N2 u).card + G.ov2 u =
      (G.N1 u).sum fun w => (G.N1 w).card - (G.N1 w ∩ G.B1 u).card := by
  let P := ((G.N1 u) ×ˢ (G.N2 u)).filter fun p => G.Adj p.1 p.2
  have h1 : P.card = (G.N2 u).sum fun z => G.diamondMult u z := by
    have hP_sum : P.card =
        ((G.N1 u) ×ˢ (G.N2 u)).sum fun p : α × α => if G.Adj p.1 p.2 then (1 : Nat) else 0 := by
      simp only [P, Finset.card_filter]
    have hRHS_sum : (G.N2 u).sum (fun z => G.diamondMult u z) =
        ((G.N1 u) ×ˢ (G.N2 u)).sum fun p : α × α => if G.Adj p.1 p.2 then (1 : Nat) else 0 := by
      rw [Finset.sum_product_right]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [diamondMult, Finset.card_filter]
    exact hP_sum.trans hRHS_sum.symm
  have h2 : P.card = (G.N1 u).sum (fun w => (G.N1 w \ G.B1 u).card : α → Nat) := by
    rw [Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (M := Nat) (s := P) (t := G.N1 u)
        (g := fun p : α × α => p.1) (f := fun _ : α × α => (1 : Nat))]
    · refine Finset.sum_congr rfl fun w hw => ?_
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
        obtain ⟨hpP, hadj⟩ := Finset.mem_filter.1 hp1
        obtain ⟨_, hz2⟩ := Finset.mem_product.1 hpP
        rw [hp2] at hadj
        rw [G.N2_eq_sdiff] at hz2
        exact Finset.mem_sdiff.2 ⟨(G.mem_N1).2 hadj, (Finset.mem_sdiff.1 hz2).2⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        obtain ⟨_, h1'⟩ := Finset.mem_filter.1 hp₁
        obtain ⟨_, h2'⟩ := Finset.mem_filter.1 hp₂
        exact Prod.ext (h1'.trans h2'.symm) hEq
      · intro z hz
        obtain ⟨hzw, hznB⟩ := Finset.mem_sdiff.1 hz
        have hzu : z ≠ u := fun h => hznB (G.mem_B1.2 (Or.inl h))
        have hzn1 : ¬ G.Adj u z := fun h => hznB (G.mem_B1.2 (Or.inr h))
        have hz2 : z ∈ G.N2 u :=
          (G.mem_N2).2 ⟨⟨w, (G.mem_N1).1 hw, (G.mem_N1).1 hzw⟩, hzu, hzn1⟩
        refine ⟨(w, z), ?_, rfl⟩
        simp [P, hw, hz2, (G.mem_N1).1 hzw]
      · intro _ _; rfl
    · intro p hp
      exact (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1
  have h3 : (G.N2 u).sum (fun z => G.diamondMult u z) = (G.N2 u).card + G.ov2 u := by
    unfold ov2
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨⟨w, huw, hwz⟩, -, -⟩ := (G.mem_N2).1 hz
    have hpos : 1 ≤ G.diamondMult u z :=
      Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨(G.mem_N1).2 huw, hwz⟩⟩
    omega
  have h4 : (G.N1 u).sum (fun w => (G.N1 w \ G.B1 u).card) =
      (G.N1 u).sum (fun w => (G.N1 w).card - (G.N1 w ∩ G.B1 u).card) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    have key := Finset.card_sdiff_add_card_inter (G.N1 w) (G.B1 u)
    omega
  omega

end GraphLevelOrder

/-! ## Towards two Seymour vertices -/

section MultipleSeymour
variable {α : Type} [LinearOrder α]

/-- Induced subgraph on `S ⊆ G.vertices`. -/
def induce (G : FiniteGraph α) (S : Finset α) (hS : S ⊆ G.vertices) : FiniteGraph α where
  vertices := S
  edges := G.edges.filter fun e => e.1 ∈ S ∧ e.2 ∈ S
  edge_valid := fun _ he => (Finset.mem_filter.1 he).2

lemma induce_isOriented {G : FiniteGraph α} (hO : G.IsOriented)
    {S : Finset α} (hS : S ⊆ G.vertices) :
    (induce G S hS).IsOriented := by
  refine ⟨fun u hu hadj => hO.1 u (hS hu) (Finset.mem_filter.1 hadj).1, ?_⟩
  intro u v huv hvu
  exact hO.2 u v (Finset.mem_filter.1 huv).1 (Finset.mem_filter.1 hvu).1

/-- A sink (`d⁺ = 0`) is trivially Seymour. -/
lemma isSeymour_of_cardN1_eq_zero {G : FiniteGraph α} {v : α} (h : G.cardN1 v = 0) :
    G.IsSeymour v := by
  unfold FiniteGraph.IsSeymour
  omega

namespace NEGraph
variable (N : NEGraph α)

/-- 2c. Every node `v ∈ R_k` (for `1 ≤ k`) has a valid `bfsParent` in `R_{k-1}`
    whenever `R_{k-1}` is nonempty and `k ≤ |V|`. -/
theorem bfsParent_isSome_of_witness {k : Nat} (hk : 1 ≤ k)
    (hk_card : k < N.G.vertices.card + 1)
    (hW_prev : N.IsWitnessLayer (k - 1))
    (hne_prev : (N.getLayer (k - 1)).Nonempty)
    {v : α} (hv : v ∈ N.getLayer k) :
    (bfsParent N v).isSome = true := by
  have hopt : N.distOpt v = some k := distOpt_eq_some_of_mem N hv hk_card
  have hdist : N.dist v = k := N.dist_eq_of_distOpt hopt
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  unfold bfsParent
  rw [hdist]
  have hne_preds : ((N.getLayer m).filter fun p => N.G.Adj p v).Nonempty := by
    obtain ⟨u, hu⟩ := hne_prev
    refine ⟨u, Finset.mem_filter.2 ⟨hu, ?_⟩⟩
    exact N.all_prev_layer_parents (by omega) hW_prev hu hv
  simp [hne_preds]

/-- 3a. Exact degree split on a witness layer: each `v ∈ R_k` has `k` intra-layer arcs
    and `δ - k` forward arcs, with `0` back arcs. -/
theorem layer_degree_split_of_witness {k : Nat}
    (hk : N.G.NoBackAt N.root k)
    (hkδ : k ≤ N.delta)
    (hsz1 : N.size (k + 1) = N.delta - k)
    (hW : N.IsWitnessLayer k)
    {v : α} (hv : v ∈ N.getLayer k) :
    (N.G.N1 v ∩ N.getLayer k).card = k ∧
    (N.G.N1 v ∩ N.getLayer (k + 1)).card = N.delta - k ∧
    (N.G.N1 v ∩ N.getSeen k).card = 0 := by
  obtain ⟨hint, hfull, _⟩ := hW v hv
  have hI : N.G.N1 v ∩ N.getLayer (k + 1) = N.getLayer (k + 1) :=
    Finset.inter_eq_right.2 hfull
  have hnb : (N.G.N1 v ∩ N.getSeen k).card = 0 := by
    dsimp [getSeen]
    rw [hk v hv, Finset.card_empty]
  dsimp [layerOutDeg, size] at hint hsz1
  refine ⟨hint, ?_, hnb⟩
  rw [hI]
  exact hsz1

/-- 4a. Exact total BFS distance for any vertex in `getLayer k` (`k ≤ |V|`). -/
theorem dist_eq_of_mem_getLayer {k : Nat} (hk : k < N.G.vertices.card + 1)
    {v : α} (hv : v ∈ N.getLayer k) :
    N.dist v = k :=
  N.dist_eq_of_distOpt (distOpt_eq_some_of_mem N hv hk)

/-- 4b. Zero back neighbors (`getBackNbrs v = ∅`) for every vertex in `getLayer k`
    when `NoBackAt N.root k` holds and `k ≤ |V|`. -/
theorem getBackNbrs_eq_empty_of_noBackAt {k : Nat} (hk_card : k < N.G.vertices.card + 1)
    (hk : N.G.NoBackAt N.root k)
    {v : α} (hv : v ∈ N.getLayer k) :
    N.getBackNbrs v = ∅ := by
  unfold getBackNbrs
  rw [N.dist_eq_of_mem_getLayer hk_card hv]
  exact hk v hv


/-- Past `δ/3` the flow count forbids shrinking: `|R_k| ≤ |R_{k+1}|`. -/
theorem size_le_size_succ_of_third_lt {k : Nat} (hO : N.G.IsOriented)
    (hk : N.G.NoBackAt N.root k) (hne : (N.getLayer k).Nonempty)
    (hkδ : k ≤ N.delta) (hsz : N.size k ≤ N.delta - k + 1)
    (hk3 : N.delta < 3 * k) :
    N.size k ≤ N.size (k + 1) := by
  have := N.layer_flow_balance hO hk hne
  omega

/-- Clean `δ = 1` helper: with `NoBackAt 1`, either `N.root` or the unique vertex in `R₁` is Seymour. -/
lemma exists_seymour_of_delta_eq_one
    (hO : N.G.IsOriented) (hδ1 : N.delta = 1)
    (hb1 : N.G.NoBackAt N.root 1) :
    ∃ v ∈ N.G.vertices, N.G.IsSeymour v := by
  by_cases hSr : N.G.IsSeymour N.root
  · exact ⟨N.root, N.root_mem, hSr⟩
  · have hirr : ¬ N.G.Adj N.root N.root := hO.1 N.root N.root_mem
    have hsz1 : (N.getLayer 1).card = 1 := by
      change N.size 1 = 1
      rw [N.size_one hirr, hδ1]
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.1 hsz1
    have hx : x ∈ N.getLayer 1 := by simp [hx_eq]
    have hx_mem : x ∈ N.G.vertices := N.getLayer_subset_vertices 1 hx
    by_cases hSx : N.G.IsSeymour x
    · exact ⟨x, hx_mem, hSx⟩
    · exfalso
      have hN1_sub : N.G.N1 x ⊆ N.getLayer 2 := by
        intro w hw
        have hmem := N1_subset_layers (G := N.G) (s := N.root) (k := 1) hb1 hx hw
        rcases Finset.mem_union.1 hmem with hw1 | hw2
        · change w ∈ N.getLayer 1 at hw1
          rw [hx_eq, Finset.mem_singleton] at hw1
          subst hw1
          exact absurd (FiniteGraph.mem_N1.1 hw) (hO.1 w hx_mem)
        · exact hw2
      have hr_adj_x : N.G.Adj N.root x := by
        have hx1 : x ∈ N.G.N1 N.root \ {N.root} := N.getLayer_one ▸ hx
        exact FiniteGraph.mem_N1.1 (Finset.mem_sdiff.1 hx1).1
      have hsub_N2r : N.G.N1 x ⊆ N.G.N2 N.root := by
        intro y hy
        have hy2 : y ∈ N.getLayer 2 := hN1_sub hy
        have hy_ne_r : y ≠ N.root := by
          intro h; subst h
          have hdisj : Disjoint (N.getLayer 0) (N.getLayer 2) := N.disjoint_getLayers (by omega)
          rw [N.getLayer_zero] at hdisj
          exact Finset.disjoint_left.1 hdisj (Finset.mem_singleton.2 rfl) hy2
        have hy_not_N1r : ¬ N.G.Adj N.root y := by
          intro hry
          have hy_mem1 : y ∈ N.getLayer 1 := by
            rw [N.getLayer_one]
            exact Finset.mem_sdiff.2 ⟨FiniteGraph.mem_N1.2 hry, mt Finset.mem_singleton.1 hy_ne_r⟩
          have hdisj : Disjoint (N.getLayer 1) (N.getLayer 2) := N.disjoint_getLayers (by omega)
          exact Finset.disjoint_left.1 hdisj hy_mem1 hy2
        exact (FiniteGraph.mem_N2).2 ⟨⟨x, hr_adj_x, FiniteGraph.mem_N1.1 hy⟩, hy_ne_r, hy_not_N1r⟩
      have hdeg_x : 1 ≤ N.G.cardN1 x := hδ1 ▸ N.delta_le x hx_mem
      have hcard_r : 1 ≤ N.G.cardN2 N.root :=
        hdeg_x.trans (Finset.card_le_card hsub_N2r)
      have hr_ns : N.G.cardN2 N.root < 1 := by
        have := (FiniteGraph.not_isSeymour_iff (G := N.G) N.root).1 hSr
        change N.G.cardN2 N.root < N.delta at this
        omega
      omega

theorem exists_seymour_in_witness_layer {j : Nat} (hO : N.G.IsOriented)
    (hj : N.G.NoBackAt N.root j) (hj1 : N.G.NoBackAt N.root (j + 1))
    (hW : N.IsWitnessLayer j) (hne : (N.getLayer j).Nonempty)
    (hne1 : (N.getLayer (j + 1)).Nonempty)
    (hkδ : j + 1 ≤ N.delta) (hsz : N.size (j + 1) ≤ N.delta - (j + 1) + 1)
    (hk3 : N.delta < 3 * (j + 1)) :
    ∃ v ∈ N.getLayer j, N.G.IsSeymour v := by
  by_contra hno
  push Not at hno
  have hns : ∀ v ∈ N.getLayer j, N.G.isNonSeymour v = true := fun v hv =>
    (isNonSeymour_iff (G := N.G) v).2 ((not_isSeymour_iff (G := N.G) v).1 (hno v hv))
  have h1 := N.size_add_two_lt_of_witness hj hj1 hns hW hne
  have h2 : N.size (j + 1) ≤ N.size (j + 2) :=
    N.size_le_size_succ_of_third_lt hO hj1 hne1 hkδ hsz hk3
  omega

/-- Master witness-chain theorem (all `δ ≥ 0`). -/
theorem exists_seymour_of_witness_chain
    (hO : N.G.IsOriented)
    (hb : ∀ j, j ≤ N.delta / 3 + 1 → N.G.NoBackAt N.root j)
    (hW : ∀ j, 1 ≤ j → j ≤ N.delta / 3 → N.IsWitnessLayer j) :
    ∃ v ∈ N.G.vertices, N.G.IsSeymour v := by
  have hirr : ¬ N.G.Adj N.root N.root := hO.1 N.root N.root_mem
  rcases Nat.eq_zero_or_pos N.delta with hδ0 | hδ_pos
  · exact ⟨N.root, N.root_mem, isSeymour_of_cardN1_eq_zero hδ0⟩
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hδ_pos) with hδ1 | hδ2
    · exact N.exists_seymour_of_delta_eq_one hO hδ1.symm (hb 1 (by omega))
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hδ2) with hδ2_eq | hδ3
      · -- Case `δ = 2`: `j = 0`, `|R₀| = 1`, `|R₁| = 2`, `2 < 3 * (0 + 1)`
        have hsz0 : (N.getLayer 0).card = 1 := by
          rw [N.getLayer_zero, Finset.card_singleton]
        have hsz1 : N.size 1 = 2 := by
          rw [N.size_one hirr, ← hδ2_eq]
        have hne0 : (N.getLayer 0).Nonempty := by
          rw [N.getLayer_zero]; exact Finset.singleton_nonempty _
        have hne1 : (N.getLayer 1).Nonempty := by
          apply Finset.card_pos.1; change 0 < N.size 1; omega
        obtain ⟨v, hv, hS⟩ := N.exists_seymour_in_witness_layer hO
          (hb 0 (by omega)) (hb 1 (by omega))
          (N.isWitnessLayer_zero hirr)
          hne0 hne1 (by omega) (by rw [Nat.zero_add]; omega) (by omega)
        exact ⟨v, N.getLayer_subset_vertices 0 hv, hS⟩
      · -- Case `3 ≤ δ`: now `1 ≤ j := N.delta / 3` holds!
        by_cases hex : ∃ j, j ≤ N.delta / 3 ∧ ∃ v ∈ N.getLayer j, N.G.IsSeymour v
        · obtain ⟨j, _, v, hv, hS⟩ := hex
          exact ⟨v, N.getLayer_subset_vertices j hv, hS⟩
        · push Not at hex
          let j := N.delta / 3
          have hj1 : 1 ≤ j := by omega
          have hjK : j + 1 ≤ N.delta := by omega
          have hns : ∀ i, i ≤ j → ∀ v ∈ N.getLayer i, N.G.isNonSeymour v = true := by
            intro i hi v hv
            exact (isNonSeymour_iff (G := N.G) v).2
              ((not_isSeymour_iff (G := N.G) v).1 (hex i hi v hv))
          have hsz_j : N.size j = N.delta - j + 1 :=
            N.layer_size_formula_of_witness hirr hb hns hW hjK j hj1 (by omega)
          have hsz_j1 : N.size (j + 1) = N.delta - (j + 1) + 1 :=
            N.layer_size_formula_of_witness hirr hb hns hW hjK (j + 1) (by omega) (by omega)
          have hne_j : (N.getLayer j).Nonempty := by
            apply Finset.card_pos.1
            change 0 < N.size j
            omega
          have hne_j1 : (N.getLayer (j + 1)).Nonempty := by
            apply Finset.card_pos.1
            change 0 < N.size (j + 1)
            omega
          obtain ⟨v, hv, hS⟩ := N.exists_seymour_in_witness_layer hO
            (hb j (by omega)) (hb (j + 1) (by omega))
            (hW j hj1 (by omega))
            hne_j hne_j1 hjK (by omega) (by omega)
          exact ⟨v, N.getLayer_subset_vertices j hv, hS⟩

end NEGraph

end MultipleSeymour

/-! ## Reduction of the conjecture to the squeeze hypothesis -/

/-- Conditional form of Seymour's conjecture: it follows from the "δ/3 squeeze" hypothesis
for every layered counterexample.  The hypothesis `hsqueeze` contains the unproved core. -/
theorem seymour_second_neighborhood_of_squeeze {α : Type} [LinearOrder α] (G : FiniteGraph α)
    (hO : G.IsOriented) (hne : G.vertices.Nonempty)
    (hsqueeze : ∀ N : NEGraph α, N.IsCounterexample →
      ∃ k, ¬ N.size (k + 1) < N.size k ∧
        (¬ N.size (k + 1) < N.size k → ∃ v ∈ N.G.vertices, N.G.IsSeymour v)) :
    ∃ v ∈ G.vertices, G.IsSeymour v := by
  by_contra hcon
  push Not at hcon
  have hC : (NEGraph.mk G hne).IsCounterexample := by
    refine ⟨hO, hne, fun x hx => ?_⟩
    exact (FiniteGraph.isNonSeymour_iff (G := G) x).2
      ((FiniteGraph.not_isSeymour_iff (G := G) x).1 (hcon x hx))
  exact (NEGraph.mk G hne).false_of_counterexample hC (hsqueeze _ hC)

/-! ### Closing the squeeze hypotheses from the witness + no-back-arc chain -/
end FiniteGraph
