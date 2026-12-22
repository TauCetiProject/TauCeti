/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.InsertCopies
public import TauCeti.Logic.Equiv.Set
public import TauCeti.Logic.Equiv.Trace
public import Mathlib.Logic.Embedding.Set
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Incidence of finite directed tangle diagrams

The combinatorial data underlying a drawing consist of coupons with ordered input and output
ports, boundary vertices, oriented interval edges and vertex-free circles. Following the
source-to-target convention of `TauCeti.WebWithBoundary`, an interval edge is indexed by
its source. Here both arities of each coupon are arbitrary, including zero. The coupon
and circle sets are separate from the wiring, so even cells with no endpoints survive.

The two boundary types classify points by the direction of the incident edge. For instance,
an upward bottom point and a downward top point both belong to the source type. Positions,
labels, embeddings and restrictions such as progressiveness are additional data. In
particular, the incidence alone does not determine a planar drawing.

As in the stacking of webs in `TauCeti.KnotTheory.Foam.WebWithBoundary.Composition`,
matching boundary points uses `Equiv.trace`. This also allows sewing two ends of a single
diagram, including the case when the last two endpoints of a component disappear. The circles
created in this way are indexed by `Equiv.TraceCycle`.
-/

public section

namespace TauCeti

/-- A finite directed diagram with boundary sources `S` and boundary targets `T`.
The two lists of ports on a coupon are numbered separately in their reading order.
The bijection uses every port and every boundary point exactly once. -/
structure TangleIncidence (S T : Type) [Finite S] [Finite T] where
  /-- Occurrences of coupons, including isolated ones. -/
  Coupon : Type
  /-- Components with no vertices. -/
  Circle : Type
  /-- There are finitely many coupons. -/
  [finiteCoupon : Finite Coupon]
  /-- There are finitely many circular edges. -/
  [finiteCircle : Finite Circle]
  /-- Number of incoming ports at each coupon. -/
  inputs : Coupon → ℕ
  /-- Number of outgoing ports at each coupon. -/
  outputs : Coupon → ℕ
  /-- Follow each interval edge from its unique source to its unique target. -/
  next : ((Σ v, Fin (outputs v)) ⊕ S) ≃ ((Σ v, Fin (inputs v)) ⊕ T)

namespace TangleIncidence

attribute [instance] finiteCoupon finiteCircle

variable {S T S' T' U : Type} [Finite S] [Finite T] [Finite S'] [Finite T'] [Finite U]

/-- Ports of a given variance together with the boundary points of that variance. -/
abbrev Ends {V : Type} (n : V → ℕ) (B : Type) := (Σ v, Fin (n v)) ⊕ B

/-- Interval edges, indexed by their initial endpoints. -/
abbrev Tail (D : TangleIncidence S T) := Ends D.outputs S

/-- Terminal endpoints of interval edges. -/
abbrev Head (D : TangleIncidence S T) := Ends D.inputs T

/-- All edges of a diagram, including components with no endpoints. -/
abbrev Edge (D : TangleIncidence S T) := D.Tail ⊕ D.Circle

/-- The boundary imbalance is exactly compensated by the coupon ports. -/
theorem sum_outputs_add_card_eq_sum_inputs_add_card (D : TangleIncidence S T) [Fintype D.Coupon] :
    (∑ v, D.outputs v) + Nat.card S = (∑ v, D.inputs v) + Nat.card T := by
  simpa only [Nat.card_sum, Nat.card_sigma, Nat.card_fin] using Nat.card_congr D.next

/-! ## Elementary diagrams -/

/-- A matching of boundary points with an independent family of circles and no coupons.
Taking both boundary types empty gives just the circles, possibly none. -/
@[expose, simps Coupon Circle]
def wires (e : S ≃ T) (C : Type) [Finite C] : TangleIncidence S T where
  Coupon := Empty
  Circle := C
  inputs := Empty.elim
  outputs := Empty.elim
  next := Equiv.sumCongr (Equiv.refl _) e

@[simp] theorem wires_next (e : S ≃ T) (C : Type) [Finite C] (s : S) :
    (wires e C).next (.inr s) = .inr (e s) := (rfl)

-- Simplify edge counts before the generic sum rule splits the endpoint types.
/-- Each source contributes one interval, in addition to the specified circles. -/
@[simp high] theorem card_edge_wires (e : S ≃ T) (C : Type) [Finite C] :
    Nat.card (wires e C).Edge = Nat.card S + Nat.card C := by
  simp [Edge, Tail, Ends, wires, Nat.card_sum]

/-- One coupon with straight attachments to its ordered boundary. For `m = n = 0`
this is an isolated coupon. -/
@[expose, simps Coupon Circle inputs outputs]
def coupon (m n : ℕ) : TangleIncidence (Fin m) (Fin n) where
  Coupon := Unit
  Circle := Empty
  inputs := fun _ => m
  outputs := fun _ => n
  next := (Equiv.sumComm _ _).trans
    (Equiv.sumCongr (Equiv.uniqueSigma (fun _ : Unit => Fin m)).symm
      (Equiv.uniqueSigma (fun _ : Unit => Fin n)))

@[simp] theorem coupon_next_input {m n : ℕ} (i : Fin m) :
    (coupon m n).next (.inr i) = .inl ⟨(), i⟩ := (rfl)

@[simp] theorem coupon_next_output {m n : ℕ} (i : Fin n) :
    (coupon m n).next (.inl ⟨(), i⟩) = .inr i := (rfl)

/-- The number of interval edges of one coupon is the sum of its arities. -/
@[simp high] theorem card_edge_coupon (m n : ℕ) :
    Nat.card (coupon m n).Edge = m + n := by
  simp [Edge, Tail, Ends, coupon, add_comm]

/-! ## Relabelling -/

section Relabel

variable {V C : Type} (D : TangleIncidence S T)
  (v : V ≃ D.Coupon) (c : C ≃ D.Circle) (s : S' ≃ S) (t : T' ≃ T)

/-- Rename the finite indexing types by giving the old name for each new name.
Within each coupon the port numbers are unchanged. The circle bijection witnesses that
the replacement circle type indexes exactly the old circles. The induced correspondence
on all edges is given by `relabelEdgeEquiv`. -/
@[expose, implicit_reducible, simps Coupon Circle inputs outputs]
def relabel (v : V ≃ D.Coupon) (c : C ≃ D.Circle) (s : S' ≃ S) (t : T' ≃ T) :
    TangleIncidence S' T' where
  Coupon := V
  Circle := C
  finiteCoupon := Finite.of_equiv _ v.symm
  finiteCircle := Finite.of_equiv _ c.symm
  inputs w := D.inputs (v w)
  outputs w := D.outputs (v w)
  next := ((Equiv.sumCongr (Equiv.sigmaCongrLeft (β := fun x => Fin (D.outputs x)) v) s).trans
    D.next).trans (Equiv.sumCongr
      (Equiv.sigmaCongrLeft (β := fun x => Fin (D.inputs x)) v) t).symm

/-- Follow an edge in the old names, then translate its target back to the new names. -/
theorem relabel_next (x : (D.relabel v c s t).Tail) :
    (D.relabel v c s t).next x =
      Sum.map (Equiv.sigmaCongrLeft (β := fun a => Fin (D.inputs a)) v).symm t.symm
        (D.next (Sum.map (Equiv.sigmaCongrLeft (β := fun a => Fin (D.outputs a)) v) s x)) :=
  (rfl)

-- Compute wiring before simplification rewrites the dependent endpoint types
-- using the field projections. The same order matters for sums and cuts.
@[simp↓] theorem relabel_next_inl (w : V) (i : Fin (D.outputs (v w))) :
    (D.relabel v c s t).next (.inl ⟨w, i⟩) =
      Sum.map (Equiv.sigmaCongrLeft (β := fun a => Fin (D.inputs a)) v).symm t.symm
        (D.next (.inl ⟨v w, i⟩)) := by
  rw [relabel_next, Sum.map_inl, Equiv.sigmaCongrLeft_apply]

@[simp↓] theorem relabel_next_inr (x : S') :
    (D.relabel v c s t).next (.inr x) =
      Sum.map (Equiv.sigmaCongrLeft (β := fun a => Fin (D.inputs a)) v).symm t.symm
        (D.next (.inr (s x))) := by
  rw [relabel_next, Sum.map_inr]

/-- Identify the relabelled edges with the original ones, using the source names for
intervals and the given circle bijection for vertex-free components. -/
def relabelEdgeEquiv : (D.relabel v c s t).Edge ≃ D.Edge :=
  (Equiv.sumCongr (Equiv.sigmaCongrLeft (β := fun a => Fin (D.outputs a)) v) s).sumCongr c

@[simp↓] theorem relabelEdgeEquiv_inl (x : (D.relabel v c s t).Tail) :
    D.relabelEdgeEquiv v c s t (.inl x) =
      .inl (Sum.map (Equiv.sigmaCongrLeft (β := fun a => Fin (D.outputs a)) v) s x) := (rfl)

@[simp↓] theorem relabelEdgeEquiv_inr (z : C) :
    D.relabelEdgeEquiv v c s t (.inr z) = .inr (c z) := (rfl)

end Relabel

/-! ## Disjoint union -/

/-- Split the endpoints of a disjoint union by summand, keeping each port number. -/
def sumEndsEquiv {V W : Type} (n : V → ℕ) (m : W → ℕ) (A B : Type) :
    Ends (Sum.elim n m) (A ⊕ B) ≃ Ends n A ⊕ Ends m B :=
  (Equiv.sumCongr (Equiv.sumSigmaDistrib (fun v => Fin (Sum.elim n m v)))
    (Equiv.refl _)).trans (Equiv.sumSumSumComm _ _ _ _)

section

variable {V W : Type} (n : V → ℕ) (m : W → ℕ) (A B : Type)

@[simp] theorem sumEndsEquiv_inl_inl (v : V) (i : Fin (n v)) :
    sumEndsEquiv n m A B (.inl ⟨.inl v, i⟩) = .inl (.inl ⟨v, i⟩) := (rfl)

@[simp] theorem sumEndsEquiv_inl_inr (w : W) (i : Fin (m w)) :
    sumEndsEquiv n m A B (.inl ⟨.inr w, i⟩) = .inr (.inl ⟨w, i⟩) := (rfl)

@[simp] theorem sumEndsEquiv_inr_inl (a : A) :
    sumEndsEquiv n m A B (.inr (.inl a)) = .inl (.inr a) := (rfl)

@[simp] theorem sumEndsEquiv_inr_inr (b : B) :
    sumEndsEquiv n m A B (.inr (.inr b)) = .inr (.inr b) := (rfl)

@[simp] theorem sumEndsEquiv_symm_inl_inl (v : V) (i : Fin (n v)) :
    (sumEndsEquiv n m A B).symm (.inl (.inl ⟨v, i⟩)) = .inl ⟨.inl v, i⟩ :=
  (sumEndsEquiv n m A B).symm_apply_eq.mpr (sumEndsEquiv_inl_inl n m A B v i).symm

@[simp] theorem sumEndsEquiv_symm_inl_inr (a : A) :
    (sumEndsEquiv n m A B).symm (.inl (.inr a)) = .inr (.inl a) :=
  (sumEndsEquiv n m A B).symm_apply_eq.mpr (sumEndsEquiv_inr_inl n m A B a).symm

@[simp] theorem sumEndsEquiv_symm_inr_inl (w : W) (i : Fin (m w)) :
    (sumEndsEquiv n m A B).symm (.inr (.inl ⟨w, i⟩)) = .inl ⟨.inr w, i⟩ :=
  (sumEndsEquiv n m A B).symm_apply_eq.mpr (sumEndsEquiv_inl_inr n m A B w i).symm

@[simp] theorem sumEndsEquiv_symm_inr_inr (b : B) :
    (sumEndsEquiv n m A B).symm (.inr (.inr b)) = .inr (.inr b) :=
  (sumEndsEquiv n m A B).symm_apply_eq.mpr (sumEndsEquiv_inr_inr n m A B b).symm

end

section Sum

variable (D : TangleIncidence S T) (F : TangleIncidence S' T')

/-- Disjoint union of diagrams. The tags on the boundary distinguish the two factors. -/
@[expose, implicit_reducible, simps Coupon Circle inputs outputs]
def sum : TangleIncidence (S ⊕ S') (T ⊕ T') where
  Coupon := D.Coupon ⊕ F.Coupon
  Circle := D.Circle ⊕ F.Circle
  inputs := Sum.elim D.inputs F.inputs
  outputs := Sum.elim D.outputs F.outputs
  next := ((sumEndsEquiv D.outputs F.outputs S S').trans (D.next.sumCongr F.next)).trans
    (sumEndsEquiv D.inputs F.inputs T T').symm

/-- Each edge stays in its own summand and has its original endpoints there. -/
@[simp↓] theorem sum_next (x : (D.sum F).Tail) :
    (D.sum F).next x = (sumEndsEquiv D.inputs F.inputs T T').symm
      (Sum.map D.next F.next (sumEndsEquiv D.outputs F.outputs S S' x)) := (rfl)

/-- Juxtaposition adds the edge counts, including circular components. -/
@[simp high] theorem card_edge_sum :
    Nat.card (D.sum F).Edge = Nat.card D.Edge + Nat.card F.Edge := by
  let e : (D.sum F).Edge ≃ D.Edge ⊕ F.Edge :=
    ((sumEndsEquiv D.outputs F.outputs S S').sumCongr (Equiv.refl _)).trans
      (Equiv.sumSumSumComm _ _ _ _)
  exact (Nat.card_congr e).trans Nat.card_sum

end Sum

/-! ## Restriction to whole cells -/

section Restrict

open Function.Embedding

variable (D : TangleIncidence S T) (V : Set D.Coupon) (E : Set D.Tail)
  (ho : ∀ v : V, ∀ i : Fin (D.outputs v), Sum.inl ⟨v.val, i⟩ ∈ E)
  (hi : ∀ v : V, ∀ i : Fin (D.inputs v), D.next.symm (.inl ⟨v.val, i⟩) ∈ E)

/-- The selected interval issuing from a retained output port. -/
def outputEdge (ho : ∀ v : V, ∀ i : Fin (D.outputs v), Sum.inl ⟨v.val, i⟩ ∈ E) :
    (Σ v : V, Fin (D.outputs v)) ↪ E :=
  codRestrict E
    ((sigmaMap (β' := fun v => Fin (D.outputs v)) (subtype (· ∈ V))
      (fun _ => .refl _)).trans .inl) (fun x => ho x.1 x.2)

/-- The selected interval arriving at a retained input port. -/
def inputEdge (hi : ∀ v : V, ∀ i : Fin (D.inputs v), D.next.symm (.inl ⟨v.val, i⟩) ∈ E) :
    (Σ v : V, Fin (D.inputs v)) ↪ E :=
  codRestrict E
    ((sigmaMap (β' := fun v => Fin (D.inputs v)) (subtype (· ∈ V))
      (fun _ => .refl _)).trans (inl.trans D.next.symm.toEmbedding)) (fun x => hi x.1 x.2)

@[simp] theorem outputEdge_val (v : V) (i : Fin (D.outputs v)) :
    (D.outputEdge V E ho ⟨v, i⟩).val = .inl ⟨v.val, i⟩ := (rfl)

@[simp] theorem inputEdge_val (v : V) (i : Fin (D.inputs v)) :
    (D.inputEdge V E hi ⟨v, i⟩).val = D.next.symm (.inl ⟨v.val, i⟩) := (rfl)

/-- Keep the coupons in `V`, the intervals in `E` and the circles in `K`. Every port
of a retained coupon must keep its interval. An endpoint at a discarded coupon becomes
a boundary vertex, just like a retained endpoint on the old boundary. -/
@[expose, simps Coupon Circle inputs outputs]
noncomputable def restrict (K : Set D.Circle)
    (ho : ∀ v : V, ∀ i : Fin (D.outputs v), Sum.inl ⟨v.val, i⟩ ∈ E)
    (hi : ∀ v : V, ∀ i : Fin (D.inputs v), D.next.symm (.inl ⟨v.val, i⟩) ∈ E) :
    TangleIncidence ↥(Set.range (D.outputEdge V E ho))ᶜ ↥(Set.range (D.inputEdge V E hi))ᶜ where
  Coupon := V
  Circle := K
  inputs v := D.inputs v
  outputs v := D.outputs v
  next := (Equiv.ofInjectiveSumCompl _ (D.outputEdge V E ho).injective).trans
    (Equiv.ofInjectiveSumCompl _ (D.inputEdge V E hi).injective).symm

/-- Both ends in the restricted diagram identify the same original interval. -/
@[simp] theorem restrict_next (K : Set D.Circle) (x : (D.restrict V E K ho hi).Tail) :
    Equiv.ofInjectiveSumCompl _ (D.inputEdge V E hi).injective ((D.restrict V E K ho hi).next x) =
      Equiv.ofInjectiveSumCompl _ (D.outputEdge V E ho).injective x :=
  (Equiv.ofInjectiveSumCompl _ (D.inputEdge V E hi).injective).apply_symm_apply _

/-- Restriction keeps exactly the chosen interval and circle cells. -/
@[simp high] theorem card_edge_restrict (K : Set D.Circle) :
    Nat.card (D.restrict V E K ho hi).Edge = Nat.card E + Nat.card K :=
  (Nat.card_congr ((Equiv.ofInjectiveSumCompl _ (D.outputEdge V E ho).injective).sumCongr
    (Equiv.refl K))).trans Nat.card_sum

end Restrict

/-! ## Sewing matching boundary points -/

section Glue

variable (D : TangleIncidence (S ⊕ U) (T ⊕ U))

/-- Separate the matched boundary points from the external endpoints on both sides
of the wiring. The two copies of `U` specify which targets to sew to which sources.
Use `relabel` first for a matching given by other decompositions of the boundary. -/
def glueEquiv : Ends D.outputs S ⊕ U ≃ Ends D.inputs T ⊕ U :=
  ((Equiv.sumAssoc _ _ _).trans D.next).trans (Equiv.sumAssoc _ _ _).symm

theorem glueEquiv_apply (x : Ends D.outputs S ⊕ U) :
    D.glueEquiv x = (Equiv.sumAssoc _ _ _).symm (D.next (Equiv.sumAssoc _ _ _ x)) := (rfl)

/-- Join each target in the distinguished summand to the corresponding source,
suppressing the resulting bivalent vertices. A closed chain entirely in the seam
produces one new circle per cycle, regardless of its length. -/
@[expose, implicit_reducible, simps Coupon Circle inputs outputs]
noncomputable def glue : TangleIncidence S T where
  Coupon := D.Coupon
  Circle := D.Circle ⊕ D.glueEquiv.TraceCycle
  inputs := D.inputs
  outputs := D.outputs
  next := D.glueEquiv.trace

@[simp] theorem glue_next : D.glue.next = D.glueEquiv.trace := (rfl)

/-- The old intervals correspond to the remaining intervals and one suppressed
source per matched pair. -/
theorem card_tail_glue_add_card :
    Nat.card D.glue.Tail + Nat.card U = Nat.card D.Tail :=
  Nat.card_sum.symm.trans (Nat.card_congr (Equiv.sumAssoc _ _ _))

/-- When each matched source leads directly out of the seam, the original circles
account for every circle after gluing. This includes an empty seam. -/
noncomputable def glueCircleEquiv
    (h : ∀ u : U, ∃ y, D.glueEquiv (.inr u) = .inl y) : D.glue.Circle ≃ D.Circle := by
  letI : IsEmpty D.glueEquiv.traceLoop := ⟨fun u => by
    obtain ⟨y, hy⟩ := h u.val
    exact Sum.inl_ne_inr (hy.symm.trans (D.glueEquiv.apply_inr_eq_inr_traceLoopPerm u))⟩
  exact Equiv.sumEmpty _ D.glueEquiv.TraceCycle

@[simp↓] theorem glueCircleEquiv_inl (h : ∀ u : U, ∃ y, D.glueEquiv (.inr u) = .inl y)
    (c : D.Circle) : D.glueCircleEquiv h (.inl c) = c := (rfl)

end Glue

/-! ## Subdivision of interval edges -/

section Cut

variable (D : TangleIncidence S T) (E : Set D.Tail)

/-- Open the diagram at one interior point on each of the chosen intervals. Each cut
gives a new boundary target for the first piece and a new source for the second. -/
@[expose, implicit_reducible, simps Coupon Circle inputs outputs]
noncomputable def cut : TangleIncidence (S ⊕ E) (T ⊕ E) where
  Coupon := D.Coupon
  Circle := D.Circle
  inputs := D.inputs
  outputs := D.outputs
  next := (((Equiv.sumAssoc _ _ _).symm.trans
    (Equiv.Perm.copySwap (· ∈ E) (fun _ => True))).trans
    (D.next.sumCongr (Equiv.refl E))).trans (Equiv.sumAssoc _ _ _)

private theorem cut_glueEquiv_apply (x : D.Tail ⊕ E) :
    (D.cut E).glueEquiv x =
      Sum.map D.next id (Equiv.Perm.copySwap (· ∈ E) (fun _ => True) x) := by
  rw [glueEquiv_apply]
  simp [cut]

/-- The first piece of a cut interval ends at its new target. -/
@[simp↓] theorem cut_glueEquiv_inl_of_mem {x : D.Tail} (hx : x ∈ E) :
    (D.cut E).glueEquiv (.inl x) = .inr ⟨x, hx⟩ := by
  rw [cut_glueEquiv_apply]
  simp [hx]

/-- An uncut interval retains both endpoints. -/
@[simp↓] theorem cut_glueEquiv_inl_of_notMem {x : D.Tail} (hx : x ∉ E) :
    (D.cut E).glueEquiv (.inl x) = .inl (D.next x) := by
  rw [cut_glueEquiv_apply]
  simp [hx]

/-- The second piece of a cut interval ends at the original target. -/
@[simp↓] theorem cut_glueEquiv_inr (x : E) :
    (D.cut E).glueEquiv (.inr x) = .inl (D.next x.val) := by
  rw [cut_glueEquiv_apply]
  simp

-- Return to the boundary coordinates of the cut diagram. On constructors,
-- sumAssoc simply moves the sum tags, leaving the ports unchanged.
private theorem cut_next_of_glueEquiv_eq {x : D.Tail ⊕ E} {y : D.Head ⊕ E}
    (h : (D.cut E).glueEquiv x = y) :
    (D.cut E).next (Equiv.sumAssoc _ _ _ x) = Equiv.sumAssoc _ _ _ y := by
  rw [glueEquiv_apply] at h
  exact (Equiv.sumAssoc _ _ _).symm_apply_eq.mp h

/-- A selected output port leads to the new boundary target of its cut. -/
@[simp↓] theorem cut_next_inl_of_mem {p : Σ v, Fin (D.outputs v)} (hp : Sum.inl p ∈ E) :
    (D.cut E).next (.inl p) = .inr (.inr ⟨_, hp⟩) :=
  D.cut_next_of_glueEquiv_eq E (D.cut_glueEquiv_inl_of_mem E hp)

/-- An uncut edge from an output port retains its old target. -/
@[simp↓] theorem cut_next_inl_of_notMem {p : Σ v, Fin (D.outputs v)} (hp : Sum.inl p ∉ E) :
    (D.cut E).next (.inl p) = Equiv.sumAssoc _ T E (.inl (D.next (.inl p))) :=
  D.cut_next_of_glueEquiv_eq E (D.cut_glueEquiv_inl_of_notMem E hp)

/-- A selected boundary source leads to the new boundary target of its cut. -/
@[simp↓] theorem cut_next_inr_inl_of_mem {s : S} (hs : Sum.inr s ∈ E) :
    (D.cut E).next (.inr (.inl s)) = .inr (.inr ⟨_, hs⟩) :=
  D.cut_next_of_glueEquiv_eq E (D.cut_glueEquiv_inl_of_mem E hs)

/-- An uncut edge from a boundary source retains its old target. -/
@[simp↓] theorem cut_next_inr_inl_of_notMem {s : S} (hs : Sum.inr s ∉ E) :
    (D.cut E).next (.inr (.inl s)) = Equiv.sumAssoc _ T E (.inl (D.next (.inr s))) :=
  D.cut_next_of_glueEquiv_eq E (D.cut_glueEquiv_inl_of_notMem E hs)

/-- The new boundary source leads to the original target of the cut interval. -/
@[simp↓] theorem cut_next_inr_inr (x : E) :
    (D.cut E).next (.inr (.inr x)) = Equiv.sumAssoc _ T E (.inl (D.next x.val)) :=
  D.cut_next_of_glueEquiv_eq E (D.cut_glueEquiv_inr E x)

/-- Suppressing the subdivisions recovers the wiring on every interval. -/
@[simp high] theorem glue_cut_next : (D.cut E).glue.next = D.next := by
  ext x
  by_cases hx : x ∈ E
  · exact (D.cut E).glueEquiv.trace_apply_of_apply_inl_eq_inr
      (D.cut_glueEquiv_inl_of_mem E hx) ⟨0, D.cut_glueEquiv_inr E ⟨x, hx⟩⟩
  · exact (D.cut E).glueEquiv.trace_apply_of_apply_inl_eq_inl
      (D.cut_glueEquiv_inl_of_notMem E hx)

/-- Suppressing the subdivisions creates no vertex-free components. -/
noncomputable def glueCutCircleEquiv : (D.cut E).glue.Circle ≃ D.Circle :=
  (D.cut E).glueCircleEquiv fun x => ⟨_, D.cut_glueEquiv_inr E x⟩

@[simp↓] theorem glueCutCircleEquiv_inl (c : D.Circle) :
    D.glueCutCircleEquiv E (.inl c) = c :=
  (D.cut E).glueCircleEquiv_inl _ c

end Cut

/-! ## Closing a permutation of wires -/

section Closure

variable (σ : Equiv.Perm U) (C : Type) [Finite C]

/-- Closing all the wires of a permutation adds one circle for every cycle, including
each fixed point. Pre-existing circles occupy the left summand. -/
noncomputable def glueWiresCircleEquiv :
    (wires ((Equiv.refl Empty).sumCongr σ) C).glue.Circle ≃
      C ⊕ Quotient (Equiv.Perm.SameCycle.setoid σ) := by
  letI : IsEmpty (wires ((Equiv.refl Empty).sumCongr σ) C).Coupon :=
    inferInstanceAs (IsEmpty Empty)
  let φ := (wires ((Equiv.refl Empty).sumCongr σ) C).glueEquiv
  let e : φ.traceLoop ≃ U := Equiv.subtypeUnivEquiv φ.mem_traceLoop_of_isEmpty
  have step (u : φ.traceLoop) : σ (e u) = e (φ.traceLoopPerm u) :=
    Sum.inr.inj (φ.apply_inr_eq_inr_traceLoopPerm u)
  have he : e.permCongr φ.traceLoopPerm = σ := by
    ext u
    rw [Equiv.permCongr_apply, ← step, e.apply_symm_apply]
  exact Equiv.sumCongr (Equiv.refl C) (Equiv.sameCycleQuotientCongr e he.symm)

@[simp↓] theorem glueWiresCircleEquiv_inl (c : C) :
    glueWiresCircleEquiv σ C (.inl c) = .inl c := (rfl)

/-- A point on the seam represents the cycle of its wire. -/
@[simp↓] theorem glueWiresCircleEquiv_inr_mk
    (x : (wires ((Equiv.refl Empty).sumCongr σ) C).glueEquiv.traceLoop) :
    glueWiresCircleEquiv σ C (.inr ⟦x⟧) = .inr ⟦x.val⟧ :=
  congrArg Sum.inr (Equiv.sameCycleQuotientCongr_mk _ _ x)

end Closure

/-! ## Stacking with an upward middle boundary -/

section Comp

open Function.Embedding

variable (D : TangleIncidence S U) (F : TangleIncidence U T)

-- Put the middle boundary last on both sides before tracing it out. The proofs name
-- this diagram privately. The exposed body of comp must spell it out for port types
-- to reduce in importing modules.
private abbrev compDiagram : TangleIncidence (S ⊕ U) (T ⊕ U) :=
  (D.sum F).relabel (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.sumComm T U)

/-- Stack two diagrams when the entire target boundary of the first is the source
boundary of the second. Every middle edge runs from the first diagram to the second.
For a boundary with both orientations, use `glue` on a relabelled disjoint union. -/
@[expose, implicit_reducible] noncomputable def comp : TangleIncidence S T :=
  ((D.sum F).relabel (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.sumComm T U)).glue

@[simp] theorem comp_Coupon : (D.comp F).Coupon = (D.Coupon ⊕ F.Coupon) := (rfl)

@[simp] theorem comp_inputs : (D.comp F).inputs = Sum.elim D.inputs F.inputs := (rfl)

@[simp] theorem comp_outputs : (D.comp F).outputs = Sum.elim D.outputs F.outputs := (rfl)

/-- The initial endpoints of the first diagram embed in the composite
by tagging each coupon on the left. -/
def compTail : D.Tail ↪ (D.comp F).Tail :=
  sumMap (sigmaMap (β' := fun v => Fin ((D.comp F).outputs v)) inl (fun _ => .refl _))
    (.refl _)

/-- The terminal endpoints of the second diagram embed in the composite by tagging
each coupon on the right. -/
def compHead : F.Head ↪ (D.comp F).Head :=
  sumMap (sigmaMap (β' := fun v => Fin ((D.comp F).inputs v)) inr (fun _ => .refl _))
    (.refl _)

@[simp] theorem compTail_inl (v : D.Coupon) (i : Fin (D.outputs v)) :
    D.compTail F (.inl ⟨v, i⟩) = .inl ⟨.inl v, i⟩ := (rfl)

@[simp] theorem compTail_inr (s : S) :
    D.compTail F (.inr s) = .inr s := (rfl)

@[simp] theorem compHead_inl (v : F.Coupon) (i : Fin (F.inputs v)) :
    D.compHead F (.inl ⟨v, i⟩) = .inl ⟨.inr v, i⟩ := (rfl)

@[simp] theorem compHead_inr (t : T) :
    D.compHead F (.inr t) = .inr t := (rfl)

-- Read terminal endpoints of the disjoint union in external and middle coordinates.
private def compTarget (y : D.Head ⊕ F.Head) : (D.comp F).Head ⊕ U :=
  (Equiv.sumAssoc (Σ v, Fin (Sum.elim D.inputs F.inputs v)) T U).symm
    (Sum.map id Sum.swap ((sumEndsEquiv D.inputs F.inputs U T).symm y))

-- The constructor computations below use the tagged sum of the two port families.
-- After simplification, only the type of a port differs: the composite has exactly
-- the inputs and outputs of that sum, by definition.
@[simp] private theorem compTarget_inl_inl (v : D.Coupon) (i : Fin (D.inputs v)) :
    D.compTarget F (.inl (.inl ⟨v, i⟩)) = .inl (.inl ⟨.inl v, i⟩) := by
  simp [compTarget]
  rfl

@[simp] private theorem compTarget_inl_inr (u : U) :
    D.compTarget F (.inl (.inr u)) = .inr u := by
  simp [compTarget]
  rfl

@[simp] private theorem compTarget_inr (y : F.Head) :
    D.compTarget F (.inr y) = .inl (D.compHead F y) := by
  rcases y with ⟨v, i⟩ | t <;> simp [compTarget] <;> rfl

private theorem compDiagram_glueEquiv_apply (x : D.Tail ⊕ F.Tail) :
    (D.compDiagram F).glueEquiv
        ((Equiv.sumAssoc (Σ v, Fin (Sum.elim D.outputs F.outputs v)) S U).symm
          ((sumEndsEquiv D.outputs F.outputs S U).symm x)) =
      D.compTarget F (Sum.map D.next F.next x) := by
  unfold compDiagram
  erw [glueEquiv_apply, Equiv.apply_symm_apply, relabel_next, sum_next]
  -- Cancel the inverse endpoint map, then split the source sum so that relabelling
  -- by reflexivity reduces to the identity on ports and boundary points alike.
  obtain ⟨y, rfl⟩ := (sumEndsEquiv D.outputs F.outputs S U).surjective x
  rw [Equiv.symm_apply_apply]
  cases y <;> rfl

private theorem comp_step_right (x : F.Tail) :
    (D.compDiagram F).glueEquiv (Sum.elim (fun p => .inl (.inl ⟨.inr p.1, p.2⟩)) Sum.inr x) =
      .inl (D.compHead F (F.next x)) := by
  rcases x with ⟨v, i⟩ | u
  · simpa using! D.compDiagram_glueEquiv_apply F (.inr (.inl ⟨v, i⟩))
  · simpa using! D.compDiagram_glueEquiv_apply F (.inr (.inr u))

private theorem comp_step_left (x : D.Tail) :
    (D.compDiagram F).glueEquiv (.inl (D.compTail F x)) =
      D.compTarget F (.inl (D.next x)) := by
  rcases x with ⟨v, i⟩ | s
  · simpa using! D.compDiagram_glueEquiv_apply F (.inl (.inl ⟨v, i⟩))
  · simpa using! D.compDiagram_glueEquiv_apply F (.inl (.inr s))

/-- Stacking along an upward boundary cannot create circles. -/
noncomputable def compCircleEquiv : (D.comp F).Circle ≃ D.Circle ⊕ F.Circle :=
  (D.compDiagram F).glueCircleEquiv fun u => ⟨_, D.comp_step_right F (.inr u)⟩

@[simp] theorem compCircleEquiv_inl (c : D.Circle ⊕ F.Circle) :
    D.compCircleEquiv F (.inl c) = c := (rfl)

/-- An edge ending at a coupon of the first factor is unaffected by stacking. -/
theorem comp_next_of_inl {x : D.Tail} {v : D.Coupon} {i : Fin (D.inputs v)}
    (hx : D.next x = .inl ⟨v, i⟩) :
    (D.comp F).next (D.compTail F x) = .inl ⟨.inl v, i⟩ := by
  dsimp only [comp, glue]
  apply Equiv.trace_apply_of_apply_inl_eq_inl
  exact (D.comp_step_left F x).trans (by rw [hx, compTarget_inl_inl])

/-- At a middle point, stacking concatenates the two incident intervals. -/
theorem comp_next_of_inr {x : D.Tail} {u : U} (hx : D.next x = .inr u) :
    (D.comp F).next (D.compTail F x) = D.compHead F (F.next (.inr u)) := by
  dsimp only [comp, glue]
  refine Equiv.trace_apply_of_apply_inl_eq_inr _ ?_ ⟨0, D.comp_step_right F (.inr u)⟩
  exact (D.comp_step_left F x).trans (by rw [hx, compTarget_inl_inr])

/-- Edges starting at coupons of the second diagram have their original targets. -/
@[simp] theorem comp_next_inl_inr (v : F.Coupon) (i : Fin (F.outputs v)) :
    (D.comp F).next (.inl ⟨.inr v, i⟩) = D.compHead F (F.next (.inl ⟨v, i⟩)) := by
  dsimp only [comp, glue]
  apply Equiv.trace_apply_of_apply_inl_eq_inl
  exact D.comp_step_right F (.inl ⟨v, i⟩)

/-- Each matched pair reduces the total number of edges by one. -/
theorem card_edge_comp_add_card :
    Nat.card (D.comp F).Edge + Nat.card U = Nat.card D.Edge + Nat.card F.Edge := by
  have ht : Nat.card (D.comp F).Tail + Nat.card U = Nat.card (D.sum F).Tail :=
    (D.compDiagram F).card_tail_glue_add_card
  have hc : Nat.card (D.comp F).Circle = Nat.card (D.sum F).Circle :=
    Nat.card_congr (D.compCircleEquiv F)
  rw [← card_edge_sum]
  simp only [Edge, Nat.card_sum] at ht ⊢
  omega

end Comp

end TangleIncidence

end TauCeti
