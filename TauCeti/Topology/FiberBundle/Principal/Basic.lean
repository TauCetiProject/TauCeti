/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Opposite
public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.MulAction
public import TauCeti.Algebra.Group.Action.Opposite
public import TauCeti.Algebra.Group.Action.TotalSpace
public import TauCeti.Topology.FiberBundle.Pullback
import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Principal bundles

A principal `G`-bundle is a fibre bundle `P` with model fibre a group `G` with a topology, whose
fibres carry right actions of `G`, such that every trivialization of its atlas intertwines the
action on the fibres with right multiplication on `G`: over a point `b` of its base set,

`e (p • g) = (b, (e p).2 * g)`.

Right actions are encoded, as in Mathlib, by actions `MulAction Gᵐᵒᵖ (P b)` of the opposite group,
with `p • g` written `MulOpposite.op g • p`. Principal structure is a mixin on Mathlib's
fibre-bundle data, in the way `VectorBundle` is: the predicate
`Bundle.Trivialization.IsEquivariant` is the analogue of `Bundle.Trivialization.IsLinear`, and the
class `TauCeti.PrincipalBundle` asks for it on every trivialization of the atlas, not only on the
preferred trivialization at each point. No second topology is put on the total space.

From equivariance alone each fibre is a `G`-torsor: the action is free
(`TauCeti.op_smul_eq_op_smul_iff`, `TauCeti.PrincipalBundle.isCancelSMul`) and transitive
(`TauCeti.PrincipalBundle.isPretransitive`). The *division map*
`TauCeti.PrincipalBundle.division G p q` is the unique `g` with `p • g = q`; in any equivariant
trivialization whose base set contains the base point it reads `(e p).2⁻¹ * (e q).2`. Coordinate
changes between equivariant trivializations are left multiplications,
`e.coordChange e' b g = e.coordChange e' b 1 * g` (`Bundle.Trivialization.coordChange_eq_mul`), so
the transition functions of a principal bundle are the `G`-valued functions
`b ↦ e.coordChange e' b 1`. In the same way an equivariant map between two fibres is, in the
preferred trivializations, left multiplication by an element of `G`, its *coordinate*
`TauCeti.PrincipalBundle.inCoordinates`; this is the analogue for principal bundles of Mathlib's
`ContinuousLinearMap.inCoordinates`, whose construction it follows. Continuity of the group
operations is not part of the structure: assuming `ContinuousMul G`, the right action is jointly
continuous on the total space (`Continuous.totalSpaceMk_smul`), and assuming `IsTopologicalGroup G`,
the division map is continuous on pairs of points in a common fibre (`Continuous.division`); both
are stated for continuous families over a varying base point, so that no cast between fibres is
needed.
Conversely to the local sections `b ↦ e⁻¹ (b, 1)` of an equivariant trivialization `e`, a section
`σ` continuous on an open set `U` determines the equivariant trivialization
`p ↦ (p.proj, division G (σ p.proj) p)` over `U`
(`TauCeti.PrincipalBundle.trivializationOfSection`). The trivial bundle `Bundle.Trivial B G`
with `G` acting by right multiplication is principal, with division map `(p, q) ↦ p⁻¹ * q`, and
the pullback `f *ᵖ P` along a continuous map `f` is principal for the same right action on its
fibres, with the same division map (`TauCeti.PrincipalBundle.pullback`).

The fibres are not given Mathlib's multiplicative `Torsor` structure: its acting group is an
`outParam`, and a group `G` is already a torsor for its own left action (`Group.instTorsor`), so
the fibre `G` of the trivial bundle cannot also be a torsor for the right action of `Gᵐᵒᵖ`.

## Main declarations

* `Bundle.Trivialization.IsEquivariant`: a trivialization intertwining the right action on the
  fibres with right multiplication on `G`.
* `TauCeti.PrincipalBundle`: every trivialization of the atlas is equivariant.
* `TauCeti.PrincipalBundle.division`: the division map of a principal bundle, with
  `TauCeti.PrincipalBundle.smul_division` and `TauCeti.PrincipalBundle.division_eq_iff`.
* `TauCeti.PrincipalBundle.map_division`: a map between fibres of principal bundles, equivariant
  along a map of the structure groups, carries the division map to the division map.
* `TauCeti.PrincipalBundle.inCoordinates`: an equivariant map between fibres, read in the preferred
  trivializations as an element of `G`, with
  `TauCeti.PrincipalBundle.trivializationAt_apply_eq_inCoordinates_mul`: it acts by left
  multiplication, `TauCeti.PrincipalBundle.inCoordinates_id`,
  `TauCeti.PrincipalBundle.inCoordinates_comp`, and its value on the trivial bundle,
  `TauCeti.PrincipalBundle.inCoordinates_trivial`.
* `Bundle.Trivialization.coordChange_eq_mul`: transition maps are left multiplications.
* `Bundle.Trivialization.coordChange_one_mul_coordChange_one`: the transition functions form a
  cocycle, and `Bundle.Trivialization.coordChange_one_inv`: they invert each other.
* `Continuous.totalSpaceMk_smul` and `Continuous.division`: continuity of the action and of the
  division map.
* `TauCeti.PrincipalBundle.trivializationOfSection`: the equivariant trivialization determined by a
  continuous local section.
* `TauCeti.PrincipalBundle.pullback`: the pullback of a principal bundle is a principal bundle.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §2–§3 (principal bundles and their translation function).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §10.1–§10.2 (principal fibre bundles and their transition functions).
* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry I*, Interscience, 1963,
  Chapter I, §5.
-/

public section

open Bundle Filter MulOpposite Set Topology

/-! ### Equivariant trivializations -/

namespace Bundle.Trivialization

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G] {P : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, MulAction Gᵐᵒᵖ (P b)]

/-- A trivialization `e` of a bundle with model fibre a group `G`, whose fibres carry right actions
of `G`, is *equivariant* if over every point `b` of its base set it intertwines the right action on
the fibre with right multiplication on `G`: `e (p • g) = (b, (e p).2 * g)`. -/
protected class IsEquivariant (e : Trivialization G (π G P)) : Prop where
  snd_apply_smul : ∀ b ∈ e.baseSet, ∀ (p : P b) (g : G), (e ⟨b, op g • p⟩).2 = (e ⟨b, p⟩).2 * g

variable (e : Trivialization G (π G P)) [e.IsEquivariant] {b : B}

/-- An equivariant trivialization turns the right action on a fibre over its base set into right
multiplication on the fibre coordinate. -/
theorem snd_apply_smul (hb : b ∈ e.baseSet) (p : P b) (g : G) :
    (e ⟨b, op g • p⟩).2 = (e ⟨b, p⟩).2 * g :=
  IsEquivariant.snd_apply_smul b hb p g

/-- An equivariant trivialization sends `p • g` over a point `b` of its base set to
`(b, (e p).2 * g)`. -/
theorem apply_smul (hb : b ∈ e.baseSet) (p : P b) (g : G) :
    e ⟨b, op g • p⟩ = (b, (e ⟨b, p⟩).2 * g) :=
  Prod.ext (e.coe_coe_fst hb) (e.snd_apply_smul hb p g)

/-- The fibrewise inverse of an equivariant trivialization turns right multiplication on the fibre
coordinate into the right action on a fibre over its base set. -/
theorem symm_apply_mul [∀ x, Nonempty (P x)] (hb : b ∈ e.baseSet) (v g : G) :
    e.symm b (v * g) = op g • e.symm b v := by
  rw [← e.symm_apply_apply_mk hb (op g • e.symm b v), e.snd_apply_smul hb, e.apply_mk_symm hb]

/-- The inverse of an equivariant trivialization sends `(b, g)` to `s • g`, where `s` is the point
over `b` with fibre coordinate `1`. -/
theorem symm_apply_eq_smul (hb : b ∈ e.baseSet) (g : G) :
    e.toOpenPartialHomeomorph.symm (b, g) =
      ⟨(e.toOpenPartialHomeomorph.symm (b, 1)).proj,
        op g • (e.toOpenPartialHomeomorph.symm (b, 1)).snd⟩ := by
  set s := e.toOpenPartialHomeomorph.symm (b, 1)
  have hsb : s.proj = b := e.proj_symm_apply' hb
  have hs : s.proj ∈ e.baseSet := by rwa [hsb]
  have hes : (e s).2 = 1 := congrArg Prod.snd (e.apply_symm_apply' hb)
  have hy : (⟨s.proj, op g • s.snd⟩ : TotalSpace G P) ∈ e.source := e.mem_source.2 hs
  refine ((e.toOpenPartialHomeomorph.eq_symm_apply hy ((e.mem_target (x := (b, g))).2 hb)).2
    ?_).symm
  rw [e.coe_coe, e.apply_smul hs, TotalSpace.eta, hes, one_mul, hsb]

/-- **Transition maps of equivariant trivializations are left multiplications.** Over a point of
both base sets, the coordinate change between two equivariant trivializations is left
multiplication by its value at `1`. -/
theorem coordChange_eq_mul (e' : Trivialization G (π G P)) [e'.IsEquivariant]
    (h : b ∈ e.baseSet) (h' : b ∈ e'.baseSet) (g : G) :
    e.coordChange e' b g = e.coordChange e' b 1 * g := by
  have hs : (e.toOpenPartialHomeomorph.symm (b, 1)).proj ∈ e'.baseSet := by
    rwa [e.proj_symm_apply' h]
  rw [coordChange, e.symm_apply_eq_smul h, e'.snd_apply_smul hs, TotalSpace.eta, coordChange]

/-- **Transition functions of equivariant trivializations form a cocycle.** Over a point of the
three base sets, the transition functions `b ↦ e.coordChange e' b 1` satisfy
`c₂₃ * c₁₂ = c₁₃`. -/
theorem coordChange_one_mul_coordChange_one (e₁ e₂ e₃ : Trivialization G (π G P))
    [e₂.IsEquivariant] [e₃.IsEquivariant] (h₁ : b ∈ e₁.baseSet) (h₂ : b ∈ e₂.baseSet)
    (h₃ : b ∈ e₃.baseSet) :
    e₂.coordChange e₃ b 1 * e₁.coordChange e₂ b 1 = e₁.coordChange e₃ b 1 := by
  rw [← e₂.coordChange_eq_mul e₃ h₂ h₃, e₁.coordChange_coordChange e₂ e₃ h₁ h₂]

/-- **Transition functions of equivariant trivializations invert each other.** Over a point of
both base sets, the transition function from `e'` to `e` is the inverse of the one from `e` to
`e'`. -/
theorem coordChange_one_inv (e' : Trivialization G (π G P)) [e'.IsEquivariant]
    (h : b ∈ e.baseSet) (h' : b ∈ e'.baseSet) :
    (e.coordChange e' b 1)⁻¹ = e'.coordChange e b 1 :=
  inv_eq_of_mul_eq_one_left <| by
    rw [e.coordChange_one_mul_coordChange_one e' e h h' h, e.coordChange_same_apply h]

/-- Equivariance of a trivialization `e` of `P` transferred along an equivariant equivalence
`h : TotalSpace G P ≃ Z` to an unbundled trivialization `t` of `proj : Z → B` holds iff `t`
intertwines the right `G`-action on `proj ⁻¹' t.baseSet` with right multiplication on `G`. -/
theorem isEquivariant_iff_of_equiv {Z : Type*} [TopologicalSpace Z] {proj : Z → B}
    [MulAction Gᵐᵒᵖ Z]
    (e : Trivialization G (π G P)) (t : Trivialization G proj) (h : TotalSpace G P ≃ Z)
    (hbase : e.baseSet = t.baseSet) (hproj : ∀ p : TotalSpace G P, proj (h p) = p.proj)
    (happ : ∀ p : TotalSpace G P, e p = t (h p))
    (hsmul : ∀ (g : G) (p : TotalSpace G P), h ⟨p.proj, op g • p.snd⟩ = op g • h p) :
    e.IsEquivariant ↔
      ∀ z : Z, proj z ∈ t.baseSet → ∀ g : G, (t (op g • z)).2 = (t z).2 * g := by
  refine ⟨fun he z hz g ↦ ?_, fun ht ↦ ⟨fun b hb y g ↦ ?_⟩⟩
  · have hzp : proj (h (h.symm z)) = (h.symm z).proj := hproj _
    rw [h.apply_symm_apply] at hzp
    have hb : (h.symm z).proj ∈ e.baseSet := hbase.symm ▸ hzp.symm ▸ hz
    have h1 := he.snd_apply_smul (h.symm z).proj hb (h.symm z).snd g
    rw [happ, hsmul, happ, h.apply_symm_apply] at h1
    exact h1
  · have h1 := ht (h ⟨b, y⟩) ((hproj ⟨b, y⟩).symm ▸ hbase ▸ hb) g
    rw [← hsmul, ← happ, ← happ] at h1
    exact h1

end Bundle.Trivialization

/-- The inverse of an equivalence from `G` that intertwines right multiplication with a right
action of `G` intertwines them too. -/
theorem Equiv.symm_op_smul_of_equivariant {G X : Type*} [Group G] [MulAction Gᵐᵒᵖ X]
    (e : G ≃ X) (he : ∀ v g : G, e (v * g) = op g • e v) (g : G) (x : X) :
    e.symm (op g • x) = e.symm x * g := by
  rw [Equiv.symm_apply_eq, he, Equiv.apply_symm_apply]

namespace TauCeti

variable (G : Type*) {B : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]

/-- A *principal `G`-bundle* is a fibre bundle with model fibre a group `G` with a topology, whose
fibres carry right actions of `G` (actions of `Gᵐᵒᵖ`), such that every trivialization of its
atlas is equivariant: it turns the action on the fibres into right multiplication on `G`.
Continuity of the group operations is not assumed; continuity results take `ContinuousMul G` or
`IsTopologicalGroup G` as extra hypotheses. -/
class PrincipalBundle : Prop where
  isEquivariant_trivialization' :
    ∀ (e : Trivialization G (π G P)) [MemTrivializationAtlas e], e.IsEquivariant

namespace PrincipalBundle

/-- Every trivialization of the atlas of a principal bundle is equivariant. -/
instance (priority := 100) isEquivariant_trivialization [PrincipalBundle G P]
    (e : Trivialization G (π G P)) [MemTrivializationAtlas e] : e.IsEquivariant :=
  isEquivariant_trivialization' e

variable {G P} [PrincipalBundle G P] {b : B}

/-! ### The fibres are torsors -/

/-- The right action on each principal fibre is free. -/
instance isCancelSMul (b : B) : IsCancelSMul Gᵐᵒᵖ (P b) where
  right_cancel' g h p hgh := by
    apply unop_injective
    have hb := mem_baseSet_trivializationAt G P b
    have he := congrArg (fun y : P b ↦ (trivializationAt G P b ⟨b, y⟩).2) hgh
    rw [← op_unop g, ← op_unop h, (trivializationAt G P b).snd_apply_smul hb,
      (trivializationAt G P b).snd_apply_smul hb, mul_right_inj] at he
    exact he

variable (G) in
/-- The division map of a principal bundle: for points `p` and `q` of the fibre over `b`, the unique
`g : G` with `p • g = q` (`TauCeti.PrincipalBundle.smul_division`,
`TauCeti.PrincipalBundle.division_eq_iff`). In any equivariant trivialization whose base set
contains `b` it reads `(e p).2⁻¹ * (e q).2`
(`TauCeti.PrincipalBundle.division_eq_of_mem_baseSet`). The group `G` is explicit, since the fibres
alone do not determine it. -/
noncomputable def division (p q : P b) : G :=
  (trivializationAt G P b ⟨b, p⟩).2⁻¹ * (trivializationAt G P b ⟨b, q⟩).2

/-- The division map of `p` and `q` carries `p` to `q`. -/
@[simp]
theorem smul_division (p q : P b) : op (division G p q) • p = q :=
  TotalSpace.mk_injective b <|
    (trivializationAt G P b).op_inv_mul_smul (fun _ _ ↦ rfl)
      (fun g z hz ↦ (trivializationAt G P b).snd_apply_smul hz z.snd g)
      (p := (⟨b, p⟩ : TotalSpace G P)) (q := (⟨b, q⟩ : TotalSpace G P))
      (mem_baseSet_trivializationAt G P b) rfl

/-- On the total space, acting on `⟨b, p⟩` by `division G p q` yields `⟨b, q⟩`. -/
theorem smul_division_mk (p q : P b) :
    op (division G p q) • (⟨b, p⟩ : TotalSpace G P) = ⟨b, q⟩ :=
  congrArg (TotalSpace.mk' G b) (smul_division p q)

/-- The division map of `p` and `q` is the unique `g` with `p • g = q`. -/
theorem division_eq_iff {p q : P b} {g : G} : division G p q = g ↔ op g • p = q := by
  rw [← op_smul_eq_op_smul_iff (x := p), smul_division]
  exact eq_comm

/-- **The action on a fibre is transitive.** -/
instance isPretransitive (b : B) : MulAction.IsPretransitive Gᵐᵒᵖ (P b) :=
  ⟨fun p q ↦ ⟨op (division G p q), smul_division p q⟩⟩

/-- The division map read in an equivariant trivialization `e` whose base set contains `b`. -/
theorem division_eq_of_mem_baseSet {e : Trivialization G (π G P)} [e.IsEquivariant]
    (hb : b ∈ e.baseSet) (p q : P b) : division G p q = (e ⟨b, p⟩).2⁻¹ * (e ⟨b, q⟩).2 :=
  division_eq_iff.2 <| TotalSpace.mk_injective b <|
    e.op_inv_mul_smul (fun _ _ ↦ rfl) (fun g z hz ↦ e.snd_apply_smul hz z.snd g)
      (p := (⟨b, p⟩ : TotalSpace G P)) (q := (⟨b, q⟩ : TotalSpace G P)) hb rfl

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
@[simp]
theorem division_self (p : P b) : division G p p = 1 := by
  simp only [division, inv_mul_cancel]

@[simp]
theorem division_smul_right (p q : P b) (g : G) : division G p (op g • q) = division G p q * g :=
  division_eq_iff.2 (by rw [op_mul, mul_smul, smul_division])

@[simp]
theorem division_smul_left (p q : P b) (g : G) : division G (op g • p) q = g⁻¹ * division G p q :=
  division_eq_iff.2 (by rw [op_mul, mul_smul, op_inv, inv_smul_smul, smul_division])

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
@[simp]
theorem division_mul_division (p q r : P b) : division G p q * division G q r = division G p r := by
  simp only [division, mul_assoc, mul_inv_cancel_left]

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
@[simp]
theorem inv_division (p q : P b) : (division G p q)⁻¹ = division G q p := by
  rw [inv_eq_iff_mul_eq_one, division_mul_division, division_self]

/-- **Equivariant maps preserve division.** If a map `φ` from a fibre of a principal `H`-bundle to a
fibre of a principal `G`-bundle is equivariant along `ψ : H → G`, then `ψ` sends the element of `H`
carrying `p` to `q` to the element of `G` carrying `φ p` to `φ q`. -/
theorem map_division {B' H : Type*} [TopologicalSpace B'] [Group H] [TopologicalSpace H]
    {Q : B' → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
    {b' : B'} {φ : Q b' → P b} {ψ : H → G}
    (hφ : ∀ (q : Q b') (h : H), φ (op h • q) = op (ψ h) • φ q) (p q : Q b') :
    ψ (division H p q) = division G (φ p) (φ q) :=
  (division_eq_iff.2 <| (hφ _ _).symm.trans <| congrArg φ (smul_division p q)).symm

/-! ### Coordinates of equivariant maps between fibres -/

omit [PrincipalBundle G P] in
/-- The **coordinate** of an equivariant map `φ : P x → P y` between fibres of a principal bundle,
in the preferred trivializations at `x₀` and `y₀`: the fibre coordinate of `φ p`, where `p` is the
point over `x` with fibre coordinate `1`. Read in these trivializations over their base sets, `φ`
is left multiplication by this element of `G`
(`TauCeti.PrincipalBundle.trivializationAt_apply_eq_inCoordinates_mul`). This is the analogue for
principal bundles of Mathlib's `ContinuousLinearMap.inCoordinates`. -/
noncomputable def inCoordinates (x₀ y₀ : B) {x y : B} (φ : P x →[Gᵐᵒᵖ] P y) : G :=
  letI := fun b ↦ nonempty_fiber_of_nonempty G P b
  (trivializationAt G P y₀ ⟨y, φ ((trivializationAt G P x₀).symm x 1)⟩).2

omit [PrincipalBundle G P] in
theorem inCoordinates_def [∀ b, Nonempty (P b)] (x₀ y₀ : B) {x y : B} (φ : P x →[Gᵐᵒᵖ] P y) :
    inCoordinates x₀ y₀ φ =
      (trivializationAt G P y₀ ⟨y, φ ((trivializationAt G P x₀).symm x 1)⟩).2 :=
  (rfl)

/-- **Equivariant maps are left multiplications in coordinates.** Over the base sets of the
preferred trivializations at `x₀` and `y₀`, the fibre coordinate of `φ p` is the coordinate of `φ`
times the fibre coordinate of `p`. -/
theorem trivializationAt_apply_eq_inCoordinates_mul {x₀ y₀ x y : B}
    (hx : x ∈ (trivializationAt G P x₀).baseSet) (hy : y ∈ (trivializationAt G P y₀).baseSet)
    (φ : P x →[Gᵐᵒᵖ] P y) (p : P x) :
    (trivializationAt G P y₀ ⟨y, φ p⟩).2 =
      inCoordinates x₀ y₀ φ * (trivializationAt G P x₀ ⟨x, p⟩).2 := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  set e := trivializationAt G P x₀
  -- The point `p` is the translate of the point with coordinate `1` by its own coordinate.
  have hp : op (e ⟨x, p⟩).2 • e.symm x 1 = p := by
    rw [← e.symm_apply_mul hx, one_mul, e.symm_apply_apply_mk hx]
  rw [inCoordinates_def, ← (trivializationAt G P y₀).snd_apply_smul hy, ← map_smul, hp]

omit [PrincipalBundle G P] in
/-- Over the base set of the preferred trivialization at `x₀`, the coordinate of the identity of a
fibre is `1`. -/
@[simp]
theorem inCoordinates_id {x₀ x : B} (hx : x ∈ (trivializationAt G P x₀).baseSet) :
    inCoordinates x₀ x₀ (.id Gᵐᵒᵖ : P x →[Gᵐᵒᵖ] P x) = 1 := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  rw [inCoordinates_def, MulActionHom.id_apply, Trivialization.apply_mk_symm _ hx]

/-- **Coordinates of a composite.** When the middle point `y` and the target `z` lie in the base
sets of the preferred trivializations at `y₀` and `z₀`, the coordinate of `ψ ∘ φ` is the coordinate
of `ψ` times that of `φ`. -/
theorem inCoordinates_comp (x₀ : B) {y₀ z₀ x y z : B}
    (hy : y ∈ (trivializationAt G P y₀).baseSet) (hz : z ∈ (trivializationAt G P z₀).baseSet)
    (ψ : P y →[Gᵐᵒᵖ] P z) (φ : P x →[Gᵐᵒᵖ] P y) :
    inCoordinates x₀ z₀ (ψ.comp φ) = inCoordinates y₀ z₀ ψ * inCoordinates x₀ y₀ φ := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  rw [inCoordinates_def, MulActionHom.comp_apply,
    trivializationAt_apply_eq_inCoordinates_mul hy hz, ← inCoordinates_def]

end PrincipalBundle

/-! ### The trivial principal bundle -/

/-- The trivial bundle `B × G`, with `G` acting on the fibres by right multiplication, is a
principal `G`-bundle. -/
instance PrincipalBundle.trivial (B G : Type*) [TopologicalSpace B] [Group G] [TopologicalSpace G] :
    PrincipalBundle G (Bundle.Trivial B G) where
  isEquivariant_trivialization' e _ := by
    rw [Trivial.eq_trivialization B G e]
    exact ⟨fun _ _ p g ↦ by simp only [Trivial.trivialization_apply, op_smul_eq_mul]⟩

/-- On the trivial principal bundle the division map is `(p, q) ↦ p⁻¹ * q`. -/
@[simp]
theorem PrincipalBundle.division_trivial {B G : Type*} [TopologicalSpace B] [Group G]
    [TopologicalSpace G] {b : B} (p q : Bundle.Trivial B G b) :
    PrincipalBundle.division G p q = p⁻¹ * q :=
  PrincipalBundle.division_eq_iff.2 (by rw [op_smul_eq_mul, mul_inv_cancel_left])

/-- On the trivial principal bundle the coordinate of an equivariant map between fibres is its
value at `1`. -/
@[simp]
theorem PrincipalBundle.inCoordinates_trivial {B G : Type*} [TopologicalSpace B] [Group G]
    [TopologicalSpace G] (x₀ y₀ : B) {x y : B}
    (φ : Bundle.Trivial B G x →[Gᵐᵒᵖ] Bundle.Trivial B G y) :
    PrincipalBundle.inCoordinates x₀ y₀ φ = φ (1 : G) := by
  have h := PrincipalBundle.trivializationAt_apply_eq_inCoordinates_mul (x₀ := x₀) (y₀ := y₀)
    (mem_univ x) (mem_univ y) φ (1 : G)
  simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply, mul_one]
    using h.symm

end TauCeti

/-! ### Continuity of the action and of the division map -/

open TauCeti TauCeti.PrincipalBundle

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G] {P : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {X : Type*} [TopologicalSpace X] {f : X → B} {p q : ∀ x, P (f x)} {g : X → G} {s : Set X}
  {x₀ : X}

/-- **The right action of a principal bundle is continuous**, for a continuous family of points
`p x` of the total space over a varying base point and a continuous family `g x` of group
elements. -/
theorem ContinuousWithinAt.totalSpaceMk_smul [ContinuousMul G]
    (hp : ContinuousWithinAt (fun x ↦ TotalSpace.mk' G (f x) (p x)) s x₀)
    (hg : ContinuousWithinAt g s x₀) :
    ContinuousWithinAt (fun x ↦ TotalSpace.mk' G (f x) (op (g x) • p x)) s x₀ := by
  set e := trivializationAt G P (f x₀)
  have hx₀ := mem_baseSet_trivializationAt G P (f x₀)
  have hf : ContinuousWithinAt f s x₀ :=
    (FiberBundle.continuous_proj G P).continuousAt.comp_continuousWithinAt hp
  have he : ContinuousWithinAt (fun x ↦ (f x, (e ⟨f x, p x⟩).2 * g x)) s x₀ :=
    hf.prodMk ((continuous_snd.continuousAt.comp_continuousWithinAt
      ((e.continuousAt (e.mem_source.2 hx₀)).comp_continuousWithinAt hp)).mul hg)
  have hsymm : ContinuousAt e.toOpenPartialHomeomorph.symm (f x₀, (e ⟨f x₀, p x₀⟩).2 * g x₀) :=
    e.continuousAt_symm (e.mem_target.2 hx₀)
  -- Over the base set of `e`, the point `p x • g x` is `e⁻¹ (f x, (e (p x)).2 * g x)`.
  have heq : ∀ {x}, f x ∈ e.baseSet →
      e.toOpenPartialHomeomorph.symm (f x, (e ⟨f x, p x⟩).2 * g x) = ⟨f x, op (g x) • p x⟩ :=
    fun hx ↦ by rw [← e.apply_smul hx, e.symm_apply_apply (e.mem_source.2 hx)]
  refine (hsymm.comp_continuousWithinAt (x := x₀) he).congr_of_eventuallyEq ?_ (heq hx₀).symm
  filter_upwards [hf (e.open_baseSet.mem_nhds hx₀)] with x hx using (heq hx).symm

/-- The right action of a principal bundle is continuous at a point: `x ↦ ⟨f x, p x • g x⟩` is
continuous at `x₀` when `x ↦ ⟨f x, p x⟩` and `g` are. -/
theorem ContinuousAt.totalSpaceMk_smul [ContinuousMul G]
    (hp : ContinuousAt (fun x ↦ TotalSpace.mk' G (f x) (p x)) x₀) (hg : ContinuousAt g x₀) :
    ContinuousAt (fun x ↦ TotalSpace.mk' G (f x) (op (g x) • p x)) x₀ :=
  (continuousWithinAt_univ _ _).1 <|
    hp.continuousWithinAt.totalSpaceMk_smul (s := univ) hg.continuousWithinAt

/-- The right action of a principal bundle is continuous on a set: `x ↦ ⟨f x, p x • g x⟩` is
continuous on `s` when `x ↦ ⟨f x, p x⟩` and `g` are. -/
theorem ContinuousOn.totalSpaceMk_smul [ContinuousMul G]
    (hp : ContinuousOn (fun x ↦ TotalSpace.mk' G (f x) (p x)) s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ TotalSpace.mk' G (f x) (op (g x) • p x)) s :=
  fun x hx ↦ (hp x hx).totalSpaceMk_smul (hg x hx)

/-- The right action of a principal bundle is continuous: `x ↦ ⟨f x, p x • g x⟩` is continuous
when `x ↦ ⟨f x, p x⟩` and `g` are. -/
theorem Continuous.totalSpaceMk_smul [ContinuousMul G]
    (hp : Continuous fun x ↦ TotalSpace.mk' G (f x) (p x)) (hg : Continuous g) :
    Continuous fun x ↦ TotalSpace.mk' G (f x) (op (g x) • p x) :=
  continuous_iff_continuousAt.2 fun _ ↦ hp.continuousAt.totalSpaceMk_smul hg.continuousAt

/-- The fibrewise right action is continuous on the total space. -/
instance TauCeti.PrincipalBundle.continuousSMul_totalSpace [ContinuousMul G] :
    ContinuousSMul Gᵐᵒᵖ (TotalSpace G P) where
  -- The total-space action is definitionally the fibrewise action in a total-space constructor;
  -- `op (unop g) = g` definitionally identifies the scalar with the original opposite scalar.
  continuous_smul := Continuous.totalSpaceMk_smul continuous_snd
    (continuous_unop.comp continuous_fst)

/-- **The division map of a principal bundle is continuous**, for two continuous families of points
`p x` and `q x` of the total space lying over a common varying base point `f x`. -/
theorem ContinuousWithinAt.division [IsTopologicalGroup G]
    (hp : ContinuousWithinAt (fun x ↦ TotalSpace.mk' G (f x) (p x)) s x₀)
    (hq : ContinuousWithinAt (fun x ↦ TotalSpace.mk' G (f x) (q x)) s x₀) :
    ContinuousWithinAt (fun x ↦ division G (p x) (q x)) s x₀ := by
  set e := trivializationAt G P (f x₀)
  have hx₀ := mem_baseSet_trivializationAt G P (f x₀)
  have hf : ContinuousWithinAt f s x₀ :=
    (FiberBundle.continuous_proj G P).continuousAt.comp_continuousWithinAt hp
  have he : ∀ {r : ∀ x, P (f x)}, ContinuousWithinAt (fun x ↦ TotalSpace.mk' G (f x) (r x)) s x₀ →
      ContinuousWithinAt (fun x ↦ (e ⟨f x, r x⟩).2) s x₀ := fun hr ↦
    continuous_snd.continuousAt.comp_continuousWithinAt
      ((e.continuousAt (e.mem_source.2 hx₀)).comp_continuousWithinAt hr)
  refine ((he hp).inv.mul (he hq)).congr_of_eventuallyEq ?_ (division_eq_of_mem_baseSet hx₀ _ _)
  filter_upwards [hf (e.open_baseSet.mem_nhds hx₀)] with x hx
  exact division_eq_of_mem_baseSet hx _ _

/-- The division map of a principal bundle is continuous at a point: `x ↦ division G (p x) (q x)`
is continuous at `x₀` when `x ↦ ⟨f x, p x⟩` and `x ↦ ⟨f x, q x⟩` are. -/
theorem ContinuousAt.division [IsTopologicalGroup G]
    (hp : ContinuousAt (fun x ↦ TotalSpace.mk' G (f x) (p x)) x₀)
    (hq : ContinuousAt (fun x ↦ TotalSpace.mk' G (f x) (q x)) x₀) :
    ContinuousAt (fun x ↦ division G (p x) (q x)) x₀ :=
  (continuousWithinAt_univ _ _).1 <|
    hp.continuousWithinAt.division (s := univ) hq.continuousWithinAt

/-- The division map of a principal bundle is continuous on a set: `x ↦ division G (p x) (q x)`
is continuous on `s` when `x ↦ ⟨f x, p x⟩` and `x ↦ ⟨f x, q x⟩` are. -/
theorem ContinuousOn.division [IsTopologicalGroup G]
    (hp : ContinuousOn (fun x ↦ TotalSpace.mk' G (f x) (p x)) s)
    (hq : ContinuousOn (fun x ↦ TotalSpace.mk' G (f x) (q x)) s) :
    ContinuousOn (fun x ↦ division G (p x) (q x)) s :=
  fun x hx ↦ (hp x hx).division (hq x hx)

/-- The division map of a principal bundle is continuous: `x ↦ division G (p x) (q x)` is
continuous when `x ↦ ⟨f x, p x⟩` and `x ↦ ⟨f x, q x⟩` are. -/
theorem Continuous.division [IsTopologicalGroup G]
    (hp : Continuous fun x ↦ TotalSpace.mk' G (f x) (p x))
    (hq : Continuous fun x ↦ TotalSpace.mk' G (f x) (q x)) :
    Continuous fun x ↦ division G (p x) (q x) :=
  continuous_iff_continuousAt.2 fun _ ↦ hp.continuousAt.division hq.continuousAt

/-! ### Trivializations from local sections -/

namespace TauCeti.PrincipalBundle

variable [IsTopologicalGroup G] (σ : ∀ b, P b) {U : Set B} (hU : IsOpen U)
  (hσ : ContinuousOn (fun b ↦ TotalSpace.mk' G b (σ b)) U)

/-- The trivialization of a principal bundle determined by a section `σ` continuous on an open set
`U`: it sends `p` over `b ∈ U` to `(b, g)`, where `g` is the division map of `σ b` and `p`, and its
inverse sends `(b, g)` to `σ b • g`. It is equivariant
(`TauCeti.PrincipalBundle.isEquivariant_trivializationOfSection`). -/
noncomputable def trivializationOfSection : Trivialization G (π G P) where
  toFun p := (p.proj, division G (σ p.proj) p.snd)
  invFun x := ⟨x.1, op x.2 • σ x.1⟩
  source := π G P ⁻¹' U
  target := U ×ˢ univ
  map_source' _ hp := ⟨hp, mem_univ _⟩
  map_target' _ hx := hx.1
  left_inv' p _ := by simp
  right_inv' x _ := by simp
  open_source := hU.preimage (FiberBundle.continuous_proj G P)
  open_target := hU.prod isOpen_univ
  continuousOn_toFun := (FiberBundle.continuous_proj G P).continuousOn.prodMk <|
    ContinuousOn.division (f := π G P) (p := fun x ↦ σ x.proj) (q := fun x ↦ x.snd)
      (hσ.comp (FiberBundle.continuous_proj G P).continuousOn fun _ hx ↦ hx) continuousOn_id
  continuousOn_invFun :=
    ContinuousOn.totalSpaceMk_smul (f := Prod.fst) (p := fun x ↦ σ x.1)
      (hσ.comp continuousOn_fst fun _ hx ↦ hx.1) continuousOn_snd
  baseSet := U
  open_baseSet := hU
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

@[simp]
theorem trivializationOfSection_apply (p : TotalSpace G P) :
    trivializationOfSection σ hU hσ p = (p.proj, division G (σ p.proj) p.snd) :=
  (rfl)

@[simp]
theorem trivializationOfSection_symm_apply (x : B × G) :
    (trivializationOfSection σ hU hσ).toOpenPartialHomeomorph.symm x = ⟨x.1, op x.2 • σ x.1⟩ :=
  (rfl)

@[simp]
theorem baseSet_trivializationOfSection : (trivializationOfSection σ hU hσ).baseSet = U :=
  (rfl)

/-- The trivialization determined by a local section is equivariant. -/
instance isEquivariant_trivializationOfSection :
    (trivializationOfSection σ hU hσ).IsEquivariant :=
  ⟨fun _ _ _ _ ↦ by simp⟩

end TauCeti.PrincipalBundle

/-! ### Pullbacks -/

section Pullback

variable {B' : Type*} [TopologicalSpace B'] [∀ b, Nonempty (P b)] {K : Type*} [FunLike K B' B]
  [ContinuousMapClass K B' B]

/-- The pullback of an equivariant trivialization is equivariant. -/
instance Bundle.Trivialization.isEquivariant_pullback (e : Trivialization G (π G P))
    [e.IsEquivariant] (f : K) : (e.pullback f).IsEquivariant :=
  ⟨fun _ hx p g ↦ e.snd_apply_smul (P := P) hx p g⟩

/-- **The pullback of a principal bundle is a principal bundle.** For a continuous map
`f : B' → B`, the pullback `f *ᵖ P` of a principal `G`-bundle `P` is a principal `G`-bundle: its
fibre over `x` is the fibre of `P` over `f x` with the same right action, and every trivialization
of its atlas is the pullback of an equivariant trivialization of `P`. -/
instance TauCeti.PrincipalBundle.pullback (f : K) : PrincipalBundle G ((f : B' → B) *ᵖ P) where
  isEquivariant_trivialization' e' he' := by
    obtain ⟨e, he, rfl⟩ := he'.out
    infer_instance

/-- The division map of the pullback of a principal bundle is the division map of the bundle:
both are characterized by the same equation `p • g = q` in the fibre of `P` over `f x`. -/
-- Not `simp`: the generic division lemmas already apply to `f *ᵖ P`, whereas after this rewrite
-- the action on the pullback fibre no longer matches the action on the fibres of `P` syntactically.
theorem TauCeti.PrincipalBundle.division_pullback (f : K) {x : B'} (p q : ((f : B' → B) *ᵖ P) x) :
    division G p q = division G (P := P) (b := f x) p q :=
  division_eq_iff.2 (smul_division (P := P) p q)

end Pullback
