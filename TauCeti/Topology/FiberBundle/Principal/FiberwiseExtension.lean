/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.Extension

/-!
# Extension of the structure group along a family of homomorphisms

Let `P` be a principal `G`-bundle over `B`, and let `ρ b : G →* H` be homomorphisms that depend on
the point `b` of the base, with `(b, g) ↦ ρ b g` continuous. This file constructs the principal
`H`-bundle `TauCeti.PrincipalBundle.FiberwiseExtend P ρ hρ` over `B` whose fibre over `b` is the
quotient of `P b × H` by

`(p • g, h) ∼ (p, ρ b g * h)`.

For a constant family this is the extension of the structure group
`TauCeti.PrincipalBundle.Extend` (`TauCeti.PrincipalBundle.FiberwiseExtend.extendEquiv`). A
varying family occurs when `G` is a group of maps `u : X → H`, `P` is pulled back to `X × B` from a
principal `G`-bundle over `B`, and `ρ (x, b) u = u x` is the evaluation at `x`. For the gauge group
of maps to `U(1)` this is the circle bundle of the universal line over `X` times a quotient by
gauge transformations. It is not an extension along one homomorphism, and not an associated bundle
of `P` for one action of `G`.

The bundle is glued from the transition functions `b ↦ ρ b (c b)`, where `c` runs over the
transition functions of `P`; they are continuous by the joint continuity of `ρ`.

## Main definitions

* `TauCeti.PrincipalBundle.FiberwiseExtend P ρ hρ`: the principal `H`-bundle.
* `TauCeti.PrincipalBundle.FiberwiseExtend.mk ρ hρ p h`: the class `[p, h]`.
* `TauCeti.PrincipalBundle.FiberwiseExtend.equivOfEquivariant`: a continuous fibrewise map
  `φ : P → Q` to a principal `H`-bundle with `φ (p • g) = φ p • ρ b g` identifies `Q` with the
  extension.
* `TauCeti.PrincipalBundle.FiberwiseExtend.extendEquiv`: comparison with
  `TauCeti.PrincipalBundle.Extend` for a constant family.
* `TauCeti.PrincipalBundle.FiberwiseExtend.pullbackEquiv`: naturality in the base.

## Main results

* `TauCeti.PrincipalBundle.FiberwiseExtend.mk_smul`,
  `TauCeti.PrincipalBundle.FiberwiseExtend.mk_eq_mk_iff`: the relation between representatives.
* `TauCeti.PrincipalBundle.FiberwiseExtend.isOpenQuotientMap_totalSpaceMk_mk`: the total space is
  the quotient of `P × H`.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 5, §§2–3 (bundles from transition functions), and Chapter 6, §§2–3.
* S. K. Donaldson, P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §5.1 (universal bundles over the product of a manifold and a quotient by gauge
  transformations).
-/

public section

open Bundle Filter MulOpposite Set Topology

namespace TauCeti.PrincipalBundle

variable {G H B : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]

section Core

variable (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  (ρ : B → G →* H) (hρ : Continuous fun q : B × G ↦ ρ q.1 q.2) [ContinuousMul H]

/-- The fibre bundle core of the extension of `P` along the family `ρ`: its charts are indexed by
the points `b` of the base, with the base set of `trivializationAt G P b`, and its transition
functions are the values `ρ x (c x)` of the family on the transition functions `c` of `P`. -/
noncomputable def fiberwiseExtendCore : FiberBundleCore B B H :=
  fiberBundleCoreOfGroupCocycle (fun b ↦ (trivializationAt G P b).baseSet)
    (fun b b' x ↦ ρ x ((trivializationAt G P b).coordChange (trivializationAt G P b') x 1))
    (fun _ _ _ x hx ↦ by
      rw [← map_mul, Trivialization.coordChange_one_mul_coordChange_one _ _ _ hx.1.1 hx.1.2 hx.2])
    H (fun b ↦ (trivializationAt G P b).open_baseSet) id (mem_baseSet_trivializationAt G P)
    fun b b' ↦ hρ.comp_continuousOn <| continuousOn_id.prodMk <|
      ((trivializationAt G P b).continuousOn_coordChange (trivializationAt G P b')).comp
        (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, mem_univ _⟩

/-- The preferred chart index of `fiberwiseExtendCore P ρ hρ` at `b` is `b`. -/
@[simp]
theorem fiberwiseExtendCore_indexAt (b : B) : (fiberwiseExtendCore P ρ hρ).indexAt b = b := by
  rw [fiberwiseExtendCore, fiberBundleCoreOfGroupCocycle_indexAt, id]

/-- The base set of chart `b` of `fiberwiseExtendCore P ρ hρ` is that of
`trivializationAt G P b`. -/
@[simp]
theorem fiberwiseExtendCore_localTriv_baseSet (b : B) :
    ((fiberwiseExtendCore P ρ hρ).localTriv b).baseSet = (trivializationAt G P b).baseSet := by
  rw [fiberwiseExtendCore, fiberBundleCoreOfGroupCocycle_localTriv_baseSet]

/-- The transition functions of the extension along `ρ` are the values of `ρ` on those of `P`. -/
@[simp]
theorem fiberwiseExtendCore_coordChange (b b' x : B) (h : H) :
    (fiberwiseExtendCore P ρ hρ).coordChange b b' x h =
      ρ x ((trivializationAt G P b).coordChange (trivializationAt G P b') x 1) * h := by
  rw [fiberwiseExtendCore, fiberBundleCoreOfGroupCocycle_coordChange, smul_eq_mul]

/-- The **extension of the structure group along a family of homomorphisms** `ρ b : G →* H`,
continuous jointly in the base point `b` and the group element: the principal `H`-bundle whose
fibre over `b` is the quotient of `P b × H` by `(p • g, h) ∼ (p, ρ b g * h)`. -/
abbrev FiberwiseExtend : B → Type _ :=
  (fiberwiseExtendCore P ρ hρ).Fiber

end Core

namespace FiberwiseExtend

variable {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [ContinuousMul H]

section Class

variable (ρ : B → G →* H) (hρ : Continuous fun q : B × G ↦ ρ q.1 q.2)

/-- Every fibre of the extension is nonempty: it contains the point with coordinate `1`. -/
instance instNonempty (b : B) : Nonempty ((fiberwiseExtendCore P ρ hρ).Fiber b) :=
  ⟨(1 : H)⟩

/-- `H` acts on the fibres of the extension by right multiplication. -/
instance instMulActionOp (b : B) : MulAction Hᵐᵒᵖ ((fiberwiseExtendCore P ρ hρ).Fiber b) :=
  (fiberwiseExtendCore P ρ hρ).mulActionFiber Hᵐᵒᵖ b

/-- The extension of a principal `G`-bundle along a family of homomorphisms `G →* H` is a principal
`H`-bundle. -/
instance instPrincipalBundle : PrincipalBundle H (fiberwiseExtendCore P ρ hρ).Fiber :=
  -- Both right actions are `FiberBundleCore.mulActionFiber` of the same core.
  principalBundle_fiberBundleCoreOfGroupCocycle _ _ _ _ _ _ _

/-- The preferred trivializations of the extension are the charts of its core. -/
theorem trivializationAt_eq_localTriv (b : B) :
    trivializationAt H (FiberwiseExtend P ρ hρ) b = (fiberwiseExtendCore P ρ hρ).localTriv b :=
  -- The preferred trivialization at `b` is, by definition, the chart of index `indexAt b`.
  congrArg (fiberwiseExtendCore P ρ hρ).localTriv (fiberwiseExtendCore_indexAt P ρ hρ b)

/-- The preferred trivialization of the extension at `b` has the base set of that of `P`. -/
@[simp]
theorem baseSet_trivializationAt (b : B) :
    (trivializationAt H (FiberwiseExtend P ρ hρ) b).baseSet = (trivializationAt G P b).baseSet := by
  rw [trivializationAt_eq_localTriv, fiberwiseExtendCore_localTriv_baseSet]

/-- The class `[p, h]` in the extension of `P` along the family `ρ`. -/
noncomputable def mk {b : B} (p : P b) (h : H) : FiberwiseExtend P ρ hρ b :=
  (ρ b (trivializationAt G P b ⟨b, p⟩).2 * h : H)

/-- The class `[p, h]` in the coordinates of the preferred chart at its base point. -/
theorem mk_def {b : B} (p : P b) (h : H) :
    mk ρ hρ p h = (ρ b (trivializationAt G P b ⟨b, p⟩).2 * h : H) :=
  (rfl)

/-- In the preferred trivialization at `b'`, the class `[p, h]` over `b` has coordinate
`ρ b g * h`, where `g` is the coordinate of `p` in the trivialization of `P` at `b'`. -/
theorem trivializationAt_mk {b' b : B} (hb : b ∈ (trivializationAt G P b').baseSet) (p : P b)
    (h : H) :
    trivializationAt H (FiberwiseExtend P ρ hρ) b' ⟨b, mk ρ hρ p h⟩ =
      (b, ρ b (trivializationAt G P b' ⟨b, p⟩).2 * h) := by
  have hb₀ := mem_baseSet_trivializationAt G P b
  rw [trivializationAt_eq_localTriv, FiberBundleCore.localTriv_apply, fiberwiseExtendCore_indexAt]
  refine Prod.ext rfl ((fiberwiseExtendCore_coordChange P ρ hρ b b' b (mk ρ hρ p h)).trans ?_)
  -- The stored coordinate of the class is an element of `H`, of which the fibre is a synonym.
  refine (mul_assoc (G := H) _ _ h).symm.trans ?_
  rw [← map_mul, ← (trivializationAt G P b).coordChange_eq_mul _ hb₀ hb]
  exact congrArg (ρ b · * h)
    ((trivializationAt G P b).coordChange_apply_snd _ (p := ⟨b, p⟩) hb₀)

/-- The quotient relation: `[p • g, h] = [p, ρ b g * h]` over the point `b`. -/
@[simp]
theorem mk_smul {b : B} (p : P b) (g : G) (h : H) :
    mk ρ hρ (op g • p) h = mk ρ hρ p (ρ b g * h) := by
  rw [mk_def, mk_def, (trivializationAt G P b).snd_apply_smul (mem_baseSet_trivializationAt G P b),
    map_mul, mul_assoc]

/-- `H` acts on classes by right multiplication of the second component. -/
@[simp]
theorem op_smul_mk {b : B} (p : P b) (h h' : H) :
    op h' • mk ρ hρ p h = mk ρ hρ p (h * h') := by
  rw [FiberBundleCore.fiber_smul, mk_def, mk_def]
  exact mul_assoc (G := H) _ _ _

/-- The map `p ↦ [p, 1]` from `P` to its extension intertwines the right action of `g` over `b`
with that of `ρ b g`. -/
theorem mk_smul_one {b : B} (p : P b) (g : G) :
    mk ρ hρ (op g • p) 1 = op (ρ b g) • mk ρ hρ p 1 := by
  rw [mk_smul, op_smul_mk, mul_one, one_mul]

/-- For a fixed point `p` of `P` over `b`, the map `h ↦ [p, h]` is a bijection from `H` onto the
fibre of the extension over `b`. -/
theorem mk_bijective {b : B} (p : P b) :
    Function.Bijective (mk ρ hρ p : H → FiberwiseExtend P ρ hρ b) :=
  Group.mulLeft_bijective (ρ b (trivializationAt G P b ⟨b, p⟩).2)

variable {ρ hρ}

/-- Two classes `[p, h₁]` and `[q, h₂]` over `b` agree exactly when `h₁ = ρ b g * h₂`, where `g` is
the element of `G` with `p • g = q`. -/
theorem mk_eq_mk_iff {b : B} {p q : P b} {h₁ h₂ : H} :
    mk ρ hρ p h₁ = mk ρ hρ q h₂ ↔ h₁ = ρ b (division G p q) * h₂ := by
  conv_lhs => rw [← smul_division (G := G) p q, mk_smul]
  exact (mk_bijective ρ hρ p).injective.eq_iff

/-- Every point of the extension is a class `[p, h]`. -/
theorem exists_mk {b : B} (z : FiberwiseExtend P ρ hρ b) : ∃ (p : P b) (h : H), mk ρ hρ p h = z :=
  let p := (FiberBundle.homeomorphAt G P b).symm 1
  ⟨p, (mk_bijective ρ hρ p).2 z⟩

end Class

end FiberwiseExtend

end TauCeti.PrincipalBundle

section Continuity

open TauCeti TauCeti.PrincipalBundle

variable {G H B Y : Type*} [TopologicalSpace B] [TopologicalSpace Y]
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [ContinuousMul H]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {ρ : B → G →* H} {f : Y → B} {p : ∀ y, P (f y)} {h : Y → H} {y₀ : Y}

/-- The classes `[p y, h y]` of a family of pairs continuous at `y₀` are continuous at `y₀`. -/
theorem ContinuousAt.totalSpaceMk_fiberwiseExtendMk
    (hρ : Continuous fun q : B × G ↦ ρ q.1 q.2)
    (hp : ContinuousAt (fun y ↦ TotalSpace.mk' G (f y) (p y)) y₀) (hh : ContinuousAt h y₀) :
    ContinuousAt (fun y ↦ TotalSpace.mk' H (f y) (FiberwiseExtend.mk ρ hρ (p y) (h y))) y₀ := by
  set e := trivializationAt G P (f y₀)
  have hy₀ := mem_baseSet_trivializationAt G P (f y₀)
  have hf : ContinuousAt f y₀ := (FiberBundle.continuous_proj G P).continuousAt.comp hp
  refine (FiberBundle.continuousAt_totalSpace H _).2 ⟨hf, ?_⟩
  -- Near `y₀`, the coordinate of the class in the chart at `f y₀` is `ρ (f y) (e (p y)).2 * h y`.
  have he : ContinuousAt (fun y ↦ ρ (f y) (e ⟨f y, p y⟩).2 * h y) y₀ :=
    (hρ.continuousAt.comp (hf.prodMk (continuous_snd.continuousAt.comp
      ((e.continuousAt (e.mem_source.2 hy₀)).comp hp)))).mul hh
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [hf (e.open_baseSet.mem_nhds hy₀)] with y hy
  exact congrArg Prod.snd (FiberwiseExtend.trivializationAt_mk ρ hρ hy (p y) (h y))

/-- The classes `[p y, h y]` of a continuous family of pairs form a continuous family. -/
theorem Continuous.totalSpaceMk_fiberwiseExtendMk (hρ : Continuous fun q : B × G ↦ ρ q.1 q.2)
    (hp : Continuous fun y ↦ TotalSpace.mk' G (f y) (p y)) (hh : Continuous h) :
    Continuous fun y ↦ TotalSpace.mk' H (f y) (FiberwiseExtend.mk ρ hρ (p y) (h y)) :=
  continuous_iff_continuousAt.2 fun _ ↦
    hp.continuousAt.totalSpaceMk_fiberwiseExtendMk hρ hh.continuousAt

end Continuity

namespace TauCeti.PrincipalBundle.FiberwiseExtend

variable {G H B : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

section Quotient

variable (P) (ρ : B → G →* H) (hρ : Continuous fun q : B × G ↦ ρ q.1 q.2) [ContinuousMul H]

/-- The map `(p, h) ↦ [p, h]` onto the total space of the extension is open. -/
theorem isOpenMap_totalSpaceMk_mk :
    IsOpenMap fun x : TotalSpace G P × H ↦
      (⟨x.1.proj, mk ρ hρ x.1.snd x.2⟩ : TotalSpace H (FiberwiseExtend P ρ hρ)) := by
  refine IsOpenMap.of_local_sections fun x₀ ↦ ?_
  set Φ := fun x : TotalSpace G P × H ↦
    (⟨x.1.proj, mk ρ hρ x.1.snd x.2⟩ : TotalSpace H (FiberwiseExtend P ρ hρ))
  set e := trivializationAt G P x₀.1.proj
  set eH := trivializationAt H (FiberwiseExtend P ρ hρ) x₀.1.proj
  have heH : eH.baseSet = e.baseSet := baseSet_trivializationAt ρ hρ _
  have hb₀ : x₀.1.proj ∈ e.baseSet := mem_baseSet_trivializationAt G P x₀.1.proj
  set g₀ := (e x₀.1).2
  have hπ := FiberBundle.continuous_proj H (FiberwiseExtend P ρ hρ)
  -- The local section through `x₀`: the point of `P` with the coordinate `g₀` of `x₀`, and the
  -- second component that gives the class the coordinate of `y`.
  set ψ : TotalSpace H (FiberwiseExtend P ρ hρ) → TotalSpace G P × H :=
    fun y ↦ (e.toOpenPartialHomeomorph.symm (y.proj, g₀), ρ y.proj g₀⁻¹ * (eH y).2)
  refine ⟨ψ, ContinuousAt.prodMk ?_ (ContinuousAt.mul ?_ ?_), Prod.ext ?_ ?_, ?_⟩
  · exact (e.toOpenPartialHomeomorph.continuousAt_symm (e.mem_target.2 hb₀)).comp
      (hπ.continuousAt.prodMk continuousAt_const)
  · exact (hρ.comp (hπ.prodMk continuous_const)).continuousAt
  · exact continuous_snd.continuousAt.comp (eH.continuousAt (eH.mem_source.2 (heH ▸ hb₀)))
  · exact e.symm_apply_mk_proj (e.mem_source.2 hb₀)
  · simp only [ψ, eH]
    rw [trivializationAt_mk ρ hρ hb₀, ← mul_assoc, ← map_mul, TotalSpace.eta, inv_mul_cancel,
      map_one, one_mul]
  · filter_upwards [hπ.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hb₀)] with y hy
    have hσ : (e.toOpenPartialHomeomorph.symm (y.proj, g₀)).proj = y.proj :=
      e.proj_symm_apply' hy
    have hσb : (e.toOpenPartialHomeomorph.symm (y.proj, g₀)).proj ∈ e.baseSet := by
      rw [hσ]
      exact hy
    refine eH.toOpenPartialHomeomorph.injOn (eH.mem_source.2 (heH ▸ hσb))
      (eH.mem_source.2 (heH ▸ hy)) ?_
    refine (trivializationAt_mk ρ hρ hσb _ _).trans (Prod.ext ?_ ?_)
    · exact hσ.trans (eH.coe_fst' (heH ▸ hy)).symm
    · simp only [ψ]
      rw [TotalSpace.eta, e.apply_symm_apply' hy, hσ, ← mul_assoc, ← map_mul, mul_inv_cancel,
        map_one, one_mul]
      rfl

/-- **The extension is the quotient of `P × H`.** The map `(p, h) ↦ [p, h]` from pairs of points of
the total space of `P` and of `H` onto the total space of the extension is an open quotient map. -/
theorem isOpenQuotientMap_totalSpaceMk_mk :
    IsOpenQuotientMap fun x : TotalSpace G P × H ↦
      (⟨x.1.proj, mk ρ hρ x.1.snd x.2⟩ : TotalSpace H (FiberwiseExtend P ρ hρ)) where
  surjective y := by
    obtain ⟨p, h, hy⟩ := exists_mk y.snd
    exact ⟨(⟨y.proj, p⟩, h), congrArg (TotalSpace.mk y.proj) hy⟩
  continuous := Continuous.totalSpaceMk_fiberwiseExtendMk hρ
    (f := fun x : TotalSpace G P × H ↦ x.1.proj) continuous_fst continuous_snd
  isOpenMap := isOpenMap_totalSpaceMk_mk P ρ hρ

end Quotient

section Equiv

/-! ### Comparison with a principal bundle receiving an equivariant map -/

variable {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q] [IsTopologicalGroup H]
  (ρ : B → G →* H) (hρ : Continuous fun q : B × G ↦ ρ q.1 q.2) (φ : ∀ b, P b → Q b)
  (hφ : ∀ b (p : P b) (g : G), φ b (op g • p) = op (ρ b g) • φ b p)
  (hφc : Continuous fun x : TotalSpace G P ↦ TotalSpace.mk' H x.proj (φ x.proj x.snd))

/-- The map `[p, h] ↦ φ p • h` on the fibre over `b`, read in the point of `P b` with coordinate
`1` in the preferred chart. -/
private noncomputable def fiberEquiv (b : B) : FiberwiseExtend P ρ hρ b ≃ Q b :=
  let p₀ : P b := (FiberBundle.homeomorphAt G P b).symm 1
  (Equiv.ofBijective (mk ρ hρ p₀) (mk_bijective ρ hρ p₀)).symm.trans
    { toFun h := op h • φ b p₀
      invFun q := division H (φ b p₀) q
      left_inv h := by dsimp only; rw [division_smul_right, division_self, one_mul]
      right_inv q := smul_division (φ b p₀) q }

include hφ in
private theorem fiberEquiv_mk {b : B} (p : P b) (h : H) :
    fiberEquiv ρ hρ φ b (mk ρ hρ p h) = op h • φ b p := by
  set p₀ : P b := (FiberBundle.homeomorphAt G P b).symm 1
  have heval (k : H) : fiberEquiv ρ hρ φ b (mk ρ hρ p₀ k) = op k • φ b p₀ := by
    simp [fiberEquiv, p₀]
  rw [← smul_division (G := G) p₀ p, mk_smul, heval, hφ, op_mul, mul_smul]

include hφ in
private theorem fiberEquiv_symm_apply {b : B} (p : P b) (q : Q b) :
    (fiberEquiv ρ hρ φ b).symm q = mk ρ hρ p (division H (φ b p) q) := by
  rw [Equiv.symm_apply_eq, fiberEquiv_mk ρ hρ φ hφ, smul_division]

/-- **The universal property of the extension along a family of homomorphisms.** Let `Q` be a
principal `H`-bundle and `φ : P → Q` a continuous fibrewise map with `φ (p • g) = φ p • ρ b g` over
every point `b` of the base. Then `[p, h] ↦ φ p • h` is an equivalence of principal `H`-bundles
from the extension of `P` along `ρ` to `Q`. -/
noncomputable def equivOfEquivariant :
    PrincipalBundle.Equiv H (FiberwiseExtend P ρ hρ) Q where
  toEquiv := fiberEquiv ρ hρ φ
  continuous_toFun := by
    rw [(isOpenQuotientMap_totalSpaceMk_mk P ρ hρ).isQuotientMap.continuous_iff]
    refine (Continuous.totalSpaceMk_smul (G := H) (P := Q)
      (f := fun x : TotalSpace G P × H ↦ x.1.proj) (p := fun x ↦ φ x.1.proj x.1.snd)
      (hφc.comp continuous_fst) continuous_snd).congr fun ⟨⟨b, p⟩, h⟩ ↦
        congrArg (TotalSpace.mk b) (fiberEquiv_mk ρ hρ φ hφ p h).symm
  continuous_invFun := by
    have := nonempty_fiber_of_nonempty G P
    refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
    set b₀ := q₀.proj
    set eP := trivializationAt G P b₀
    -- Near `q₀`, the inverse is computed in the local section of `P` with coordinate `1`.
    have hσ : ContinuousAt (fun q : TotalSpace H Q ↦ TotalSpace.mk' G q.proj (eP.symm q.proj 1))
        q₀ := (eP.continuousAt_totalSpaceMk_symm (mem_baseSet_trivializationAt G P b₀) 1).comp
      (FiberBundle.continuous_proj H Q).continuousAt
    exact (hσ.totalSpaceMk_fiberwiseExtendMk hρ
      ((hφc.continuousAt.comp hσ).division (f := TotalSpace.proj) (q := fun q ↦ q.snd)
        continuousAt_id)).congr_of_eventuallyEq
      (Eventually.of_forall fun ⟨b, y⟩ ↦
        congrArg (TotalSpace.mk b) (fiberEquiv_symm_apply ρ hρ φ hφ (eP.symm b 1) y))
  map_smul b z h := by
    obtain ⟨p, h', rfl⟩ := exists_mk z
    rw [op_smul_mk, fiberEquiv_mk ρ hρ φ hφ, fiberEquiv_mk ρ hρ φ hφ, op_mul, mul_smul]

/-- The equivalence of the universal property sends `[p, h]` to `φ p • h`. -/
@[simp]
theorem equivOfEquivariant_mk {b : B} (p : P b) (h : H) :
    (equivOfEquivariant ρ hρ φ hφ hφc).toEquiv b (mk ρ hρ p h) = op h • φ b p :=
  fiberEquiv_mk ρ hρ φ hφ p h

/-- The inverse equivalence of the universal property, read in any point `p` of `P` over `b`. -/
theorem equivOfEquivariant_symm_apply {b : B} (p : P b) (q : Q b) :
    ((equivOfEquivariant ρ hρ φ hφ hφc).toEquiv b).symm q =
      mk ρ hρ p (division H (φ b p) q) :=
  fiberEquiv_symm_apply ρ hρ φ hφ p q

/-- An equivariant fibrewise map out of the extension is determined by its values on the classes
`[p, 1]`; so the equivalence of the universal property is the only one that sends `[p, 1]` to
`φ p`. -/
theorem equivOfEquivariant_unique (ψ : PrincipalBundle.Equiv H (FiberwiseExtend P ρ hρ) Q)
    (hψ : ∀ b (p : P b), ψ.toEquiv b (mk ρ hρ p 1) = φ b p) :
    ψ = equivOfEquivariant ρ hρ φ hφ hφc := by
  refine PrincipalBundle.Equiv.ext fun b z ↦ ?_
  obtain ⟨p, h, rfl⟩ := exists_mk z
  rw [equivOfEquivariant_mk, ← hψ, ← ψ.map_smul, op_smul_mk, one_mul]

end Equiv

section Constant

variable (P) [IsTopologicalGroup H]

/-- **The extension along a constant family is the extension of the structure group.** For one
continuous homomorphism `σ : G →* H`, the class `[p, h]` corresponds to the class `[p, h]` in
`TauCeti.PrincipalBundle.Extend P σ`. -/
noncomputable def extendEquiv (σ : G →* H) (hσ : Continuous σ) :
    PrincipalBundle.Equiv H (FiberwiseExtend P (fun _ ↦ σ) (hσ.comp continuous_snd))
      (Extend P σ hσ) :=
  equivOfEquivariant _ _ (fun _ p ↦ Extend.inl σ hσ p) (fun _ p g ↦ Extend.inl_smul σ hσ p g)
    (Extend.continuous_inl P σ hσ)

/-- The comparison with the extension of the structure group preserves classes. -/
@[simp]
theorem extendEquiv_mk (σ : G →* H) (hσ : Continuous σ) {b : B} (p : P b) (h : H) :
    (extendEquiv P σ hσ).toEquiv b (mk (fun _ ↦ σ) (hσ.comp continuous_snd) p h) =
      Extend.mk σ hσ p h := by
  rw [extendEquiv, equivOfEquivariant_mk, Extend.smul_inl]

end Constant

section Pullback

variable {B' : Type*} [TopologicalSpace B'] [∀ b, Nonempty (P b)] [IsTopologicalGroup H]

/-- **Naturality of the extension along a family.** For a continuous map `f : B' → B`, the extension
of the pullback `f *ᵖ P` along the family `x ↦ ρ (f x)` is the pullback along `f` of the extension
of `P` along `ρ`. -/
noncomputable def pullbackEquiv (ρ : B → G →* H) (hρ : Continuous fun q : B × G ↦ ρ q.1 q.2)
    (f : C(B', B)) :
    PrincipalBundle.Equiv H
      (FiberwiseExtend (⇑f *ᵖ P) (fun x ↦ ρ (f x)) (hρ.comp (f.continuous.prodMap continuous_id)))
      (⇑f *ᵖ (FiberwiseExtend P ρ hρ)) :=
  equivOfEquivariant (P := ⇑f *ᵖ P) (Q := ⇑f *ᵖ (FiberwiseExtend P ρ hρ)) _ _
    (fun _ p ↦ mk ρ hρ p 1)
    (fun _ p g ↦ mk_smul_one ρ hρ p g)
    (Bundle.Pullback.continuous_iff.2 ⟨Pullback.continuous_proj G P f,
      hρ.totalSpaceMk_fiberwiseExtendMk (Pullback.continuous_lift G P f) continuous_const⟩)

/-- The naturality equivalence sends the class of `(p, h)`, for `p` in the fibre of `P` over `f x`,
to the class of `(p, h)`. -/
@[simp]
theorem pullbackEquiv_mk (ρ : B → G →* H) (hρ : Continuous fun q : B × G ↦ ρ q.1 q.2)
    (f : C(B', B)) {x : B'} (p : P (f x)) (h : H) :
    (pullbackEquiv ρ hρ f).toEquiv x (mk (P := ⇑f *ᵖ P) (fun x ↦ ρ (f x))
      (hρ.comp (f.continuous.prodMap continuous_id)) p h) = mk ρ hρ p h :=
  (equivOfEquivariant_mk (P := ⇑f *ᵖ P) (Q := ⇑f *ᵖ (FiberwiseExtend P ρ hρ)) _ _ _ _ _ p
    h).trans <| (op_smul_mk ρ hρ p 1 h).trans <| by rw [one_mul]

end Pullback

end TauCeti.PrincipalBundle.FiberwiseExtend
