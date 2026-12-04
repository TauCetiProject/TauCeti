/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Action.TotalSpace
public import TauCeti.Topology.FiberBundle.Principal.Reduction
public import TauCeti.Topology.FiberBundle.Reduction
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.Orientation
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Twist

/-!
# Locally equivalent lifts differ by a twist

Let `s` and `t` be lifts of the orthonormal frame bundle of a real vector bundle `E → X` along
`ρ : G →* GL(ℝⁿ)`, with principal `G`-bundles `P` and `P'`, and let `μ : G × H →* G` be a continuous
homomorphism with `ρ ∘ μ = ρ ∘ fst` and `μ (g, 1) = g`, such that `μ (1, ·)` is a topological
embedding of `H` onto the kernel of `ρ`; then `μ (1, h)` is central in `G`. This file shows that if
`s` and `t` are *locally equivalent*, that is near every point they have continuous local sections
with the same frames, then `t` is equivalent to the twist `s.twist Q` of `s` by some principal
`H`-bundle `Q` (`TauCeti.OrthonormalFrameLift.exists_twist_equiv_of_forall_exists_continuousOn`).
Together with `TauCeti.OrthonormalFrameLift.nonempty_twist_equiv_self_iff`, which says that the
stabilizer of every class is the class of the trivial bundle, this says that principal `H`-bundles
act freely and transitively on the equivalence classes of lifts locally equivalent to `s`.

**The difference bundle.** The pairs `(p, p')` of points of `P` and `P'` over the same point with
the same frame form a reduction of the fibre product `P ×_X P'` to the subgroup `K ⊆ G × G` of the
pairs `(g, g')` with `ρ g = ρ g'`. It is locally trivial, since local sections of `s` and `t` with
the same frames are local sections of it, so it is a principal `K`-bundle. Since `g⁻¹ g'` lies in
the kernel of `ρ`, it is `μ (1, χ (g, g'))` for a unique `χ (g, g') ∈ H`, and `χ : K →* H` is a
continuous homomorphism because `μ (1, ·)` is central and an embedding. The **difference bundle**
`Q` is the extension of the pairs with the same frame along `χ`.

**The comparison.** The twist `s.twist Q` has principal bundle `(P ×_X Q) ×_μ G`. The map
`(p, [(r, r'), h]) ↦ r' • (r⁻¹ p) μ (1, h)`, where `r⁻¹ p` is the element of `G` carrying `r` to
`p`, does not depend on the representative `[(r, r'), h]`, is `μ`-equivariant, preserves frames,
and is continuous, as near every point it is given by a fixed local section of the pairs with the
same frame. By the universal property of the extension of structure group, it induces the
equivalence `s.twist Q ≃ t`.

For `Spinᶜ` structures, two structures inducing the same orientation are locally equivalent, so
principal `U(1)`-bundles act transitively on the `Spinᶜ` structures with a given orientation
(`TauCeti.SpinCStructure.exists_twist_equiv_iff_fiberOrientation_eq`).

## Main results

* `TauCeti.OrthonormalFrameLift.fiberOrientation_twist`: when `G` acts by transformations of
  positive determinant, twisting preserves the induced orientation.
* `TauCeti.OrthonormalFrameLift.exists_twist_equiv_of_forall_exists_continuousOn`: locally
  equivalent lifts differ by a twist.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

noncomputable section

open Bundle MulOpposite Set Topology TauCeti.PrincipalBundle

universe w

namespace TauCeti

namespace OrthonormalFrameLift

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] {n : ℕ}
  {G : Type w} [Group G] [TopologicalSpace G]
  {ρ : G →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)}

/-! ### Pairs of points with the same frame -/

section SameFrame

variable (s t : OrthonormalFrameLift F E n G ρ)

/-- If `p` and `p'` have the same frame, so do `p • g` and `p' • g'` exactly when
`ρ g = ρ g'`. -/
private theorem frameAt_smul_eq_frameAt_smul_iff {x : X} {p : s.P x} {p' : t.P x}
    (h : t.frameAt p' = s.frameAt p) (g g' : G) :
    t.frameAt (op g' • p') = s.frameAt (op g • p) ↔ ρ g = ρ g' := by
  refine ⟨fun h' ↦ LinearEquiv.ext fun v ↦ ?_, fun h' ↦ LinearIsometryEquiv.ext fun v ↦ ?_⟩
  · have hv := congrArg (· (WithLp.toLp 2 v)) h'
    simp only [frameAt_smul, h] at hv
    exact congrArg WithLp.ofLp ((s.frameAt p).injective hv).symm
  · rw [← WithLp.toLp_ofLp 2 v, frameAt_smul, frameAt_smul, h, h']

variable (ρ) in
/-- The pairs `(g, g')` of elements of `G` with `ρ g = ρ g'`: the elements of `G × G` that keep
two points with the same frame at the same frame. -/
private def sameFrameSubgroup : Subgroup (G × G) :=
  (ρ.comp (MonoidHom.fst G G)).eqLocus (ρ.comp (MonoidHom.snd G G))

omit [TopologicalSpace G] in
private theorem mem_sameFrameSubgroup {k : G × G} : k ∈ sameFrameSubgroup ρ ↔ ρ k.1 = ρ k.2 :=
  Iff.rfl

/-- The points `(p, p')` of the fibre product `P ×_X P'` of the principal bundles of `s` and `t`
whose two components have the same frame. -/
private def sameFramePoints : Set (TotalSpace (G × G) (FiberProd s.P t.P)) :=
  {z | t.frameAt z.snd.snd = s.frameAt z.snd.fst}

/-- An element of `G × G` keeps a point of `sameFramePoints` in it exactly when it lies in
`sameFrameSubgroup`. -/
private theorem smul_mem_sameFramePoints_iff {z : TotalSpace (G × G) (FiberProd s.P t.P)}
    (hz : z ∈ sameFramePoints s t) (k : G × G) :
    op k • z ∈ sameFramePoints s t ↔ k ∈ sameFrameSubgroup ρ :=
  (frameAt_smul_eq_frameAt_smul_iff s t hz k.1 k.2).trans mem_sameFrameSubgroup.symm

/-- The fibre over `x` of the pairs with the same frame. -/
private abbrev SameFrameFiber (x : X) : Type w :=
  {z : FiberProd s.P t.P x // t.frameAt z.snd = s.frameAt z.fst}

variable {s t}

private instance instMulActionSameFrameFiber (x : X) :
    MulAction (sameFrameSubgroup ρ)ᵐᵒᵖ (SameFrameFiber s t x) where
  smul k z := ⟨op (k.unop : G × G) • z.val,
    (frameAt_smul_eq_frameAt_smul_iff s t z.property _ _).2 k.unop.property⟩
  one_smul z := Subtype.ext (one_smul _ z.val)
  mul_smul k k' z := Subtype.ext (mul_smul (op (k.unop : G × G)) (op (k'.unop : G × G)) z.val)

private theorem SameFrameFiber.val_smul {x : X} (k : (sameFrameSubgroup ρ)ᵐᵒᵖ)
    (z : SameFrameFiber s t x) : (k • z).val = op (k.unop : G × G) • z.val :=
  (rfl)

variable (s t)

/-- The total space of the pairs with the same frame is the set `sameFramePoints`. -/
private def sameFrameTotalSpaceEquiv :
    TotalSpace (sameFrameSubgroup ρ) (SameFrameFiber s t) ≃ sameFramePoints s t where
  toFun p := ⟨⟨p.proj, p.snd.val⟩, p.snd.property⟩
  invFun p := ⟨p.val.proj, ⟨p.val.snd, p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instTopologicalSpaceSameFrameTotalSpace :
    TopologicalSpace (TotalSpace (sameFrameSubgroup ρ) (SameFrameFiber s t)) :=
  .induced (fun p ↦ (⟨p.proj, p.snd.val⟩ : TotalSpace (G × G) (FiberProd s.P t.P)))
    inferInstance

/-- The total space of the pairs with the same frame is homeomorphic to `sameFramePoints`. -/
private def sameFrameTotalSpaceHomeomorph :
    TotalSpace (sameFrameSubgroup ρ) (SameFrameFiber s t) ≃ₜ sameFramePoints s t :=
  (sameFrameTotalSpaceEquiv s t).toHomeomorphOfIsInducing <|
    IsInducing.subtypeVal.of_comp_iff.1 (IsInducing.induced _)

private theorem SameFrameFiber.isInducing_totalSpaceMk (x : X) :
    IsInducing (TotalSpace.mk x : SameFrameFiber s t x →
      TotalSpace (sameFrameSubgroup ρ) (SameFrameFiber s t)) :=
  (IsInducing.induced _).of_comp_iff.1
    ((FiberBundle.totalSpaceMk_isInducing (G × G) (FiberProd s.P t.P) x).comp
      IsEmbedding.subtypeVal.isInducing)

end SameFrame

/-! ### The pairs with the same frame as a principal bundle -/

section Bundle

variable [IsTopologicalGroup G] {s t : OrthonormalFrameLift F E n G ρ}

/-- Continuous local sections of `s` and `t` with the same frames make the pairs with the same
frame a locally trivial reduction of `P ×_X P'` to `sameFrameSubgroup ρ`. -/
private theorem isLocallyTrivialReduction_sameFramePoints
    (hloc : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ (p : ∀ y, s.P y) (p' : ∀ y, t.P y),
      ContinuousOn (fun y ↦ TotalSpace.mk' G y (p y)) U ∧
      ContinuousOn (fun y ↦ TotalSpace.mk' G y (p' y)) U ∧
      ∀ y ∈ U, t.frameAt (p' y) = s.frameAt (p y)) :
    IsLocallyTrivialReduction (TotalSpace.proj : TotalSpace (G × G) (FiberProd s.P t.P) → X)
      (sameFrameSubgroup ρ) (sameFramePoints s t) :=
  isLocallyTrivialReduction_of_forall_exists_section
    (fun _ hz k ↦ smul_mem_sameFramePoints_iff s t hz k) fun x ↦ by
  obtain ⟨U, hU, hxU, p, p', hp, hp', hpp'⟩ := hloc x
  refine ⟨U, hU, hxU, fun y ↦ FiberProd.mk (p y) (p' y), fun y hy ↦ hpp' y hy, ?_⟩
  exact FiberProd.isInducing_diag.continuousOn_iff.2 (hp.prodMk hp')

/-- The fibre bundle of the pairs with the same frame, with fibre `sameFrameSubgroup ρ`. -/
@[instance_reducible]
private def sameFrameFiberBundle (hS : IsLocallyTrivialReduction
      (TotalSpace.proj : TotalSpace (G × G) (FiberProd s.P t.P) → X)
      (sameFrameSubgroup ρ) (sameFramePoints s t)) :
    FiberBundle (sameFrameSubgroup ρ) (SameFrameFiber s t) :=
  hS.atlas.fiberBundleOfHomeomorph (sameFrameTotalSpaceHomeomorph s t) (fun _ ↦ rfl)
    (SameFrameFiber.isInducing_totalSpaceMk s t)

omit [IsTopologicalGroup G] in
/-- The pairs with the same frame form a principal `sameFrameSubgroup ρ`-bundle. -/
private theorem principalBundle_sameFrameFiber (hS : IsLocallyTrivialReduction
      (TotalSpace.proj : TotalSpace (G × G) (FiberProd s.P t.P) → X)
      (sameFrameSubgroup ρ) (sameFramePoints s t)) :
    letI := sameFrameFiberBundle hS
    PrincipalBundle (sameFrameSubgroup ρ) (SameFrameFiber s t) :=
  letI := reductionMulAction (H := sameFrameSubgroup ρ) (S := sameFramePoints s t)
    fun _ hz k hk ↦ (smul_mem_sameFramePoints_iff s t hz k).2 hk
  hS.atlas.principalBundle_of_homeomorph _ _ _
    (fun x z k ↦ Subtype.ext
      (coe_reductionMulAction_smul _ k (sameFrameTotalSpaceHomeomorph s t ⟨x, z⟩)).symm)
    fun e he z hz k ↦ by
    rw [hS.atlas_charts] at he
    obtain ⟨x, rfl⟩ := he
    rw [reductionMulAction_smul_eq_mk _ k z
      ((smul_mem_sameFramePoints_iff s t z.property k).2 k.property)]
    exact congrArg Prod.snd (hS.atlas_trivAt_mk_smul x k z _ hz)

end Bundle

/-! ### The character of the pairs with the same frame -/

section Character

variable {H : Type w} [Group H] {μ : G × H →* G}
  (hμ₁ : μ.comp (MonoidHom.inl G H) = MonoidHom.id G)
  (hρμ : ρ.comp μ = ρ.comp (MonoidHom.fst G H)) (hker : ∀ g, ρ g = 1 → ∃ h, μ (1, h) = g)

omit [TopologicalSpace G] in
include hμ₁ in
/-- `μ (g, 1) = g`. -/
private theorem apply_one_eq (g : G) : μ (g, 1) = g := by
  simpa only [MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.id_apply] using
    DFunLike.congr_fun hμ₁ g

omit [TopologicalSpace G] in
include hμ₁ in
/-- `μ (1, h)` is central: `(1, h)` commutes with `(g, 1)` in `G × H`. -/
private theorem apply_one_mul_comm (h : H) (g : G) : μ (1, h) * g = g * μ (1, h) := by
  conv_lhs => rw [← apply_one_eq hμ₁ g]
  conv_rhs => rw [← apply_one_eq hμ₁ g]
  rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, mul_one, one_mul, mul_one]

omit [TopologicalSpace G] in
include hμ₁ in
/-- `μ (g, h) = g * μ (1, h)`. -/
private theorem apply_eq_mul (g : G) (h : H) : μ (g, h) = g * μ (1, h) := by
  rw [← apply_one_eq hμ₁ g, ← map_mul, Prod.mk_mul_mk, one_mul, mul_one, apply_one_eq hμ₁]

omit [TopologicalSpace G] in
include hρμ in
/-- `μ (1, h)` lies in the kernel of `ρ`. -/
private theorem map_apply_one (h : H) : ρ (μ (1, h)) = 1 := by
  simpa only [MonoidHom.comp_apply, MonoidHom.coe_fst, map_one] using
    DFunLike.congr_fun hρμ (1, h)

omit [TopologicalSpace G] in
include hker in
private theorem exists_apply_one_eq (k : sameFrameSubgroup ρ) :
    ∃ h, μ (1, h) = (k : G × G).1⁻¹ * (k : G × G).2 :=
  hker _ (by rw [map_mul, map_inv, mem_sameFrameSubgroup.1 k.property, inv_mul_cancel])

variable [TopologicalSpace H] (hι : IsEmbedding fun h ↦ μ (1, h))

include hμ₁ in
/-- The **character** of `sameFrameSubgroup ρ`: the element `h` of `H` with
`μ (1, h) = g⁻¹ * g'` for a pair `(g, g')` with `ρ g = ρ g'`. -/
private def sameFrameCharacter : sameFrameSubgroup ρ →* H where
  toFun k := (exists_apply_one_eq hker k).choose
  map_one' := hι.injective <| (exists_apply_one_eq hker 1).choose_spec.trans <| by
    simp only [OneMemClass.coe_one, Prod.fst_one, Prod.snd_one, inv_one, mul_one,
      Prod.mk_one_one, map_one]
  map_mul' k k' := hι.injective <| (exists_apply_one_eq hker (k * k')).choose_spec.trans <| by
    have hmul (a b : H) : μ (1, a * b) = μ (1, a) * μ (1, b) := by
      rw [← map_mul, Prod.mk_mul_mk, one_mul]
    rw [hmul, (exists_apply_one_eq hker k).choose_spec, (exists_apply_one_eq hker k').choose_spec,
      Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul]
    calc ((k : G × G).1 * (k' : G × G).1)⁻¹ * ((k : G × G).2 * (k' : G × G).2)
        = (k' : G × G).1⁻¹ * ((k : G × G).1⁻¹ * (k : G × G).2) * (k' : G × G).2 := by group
      _ = ((k : G × G).1⁻¹ * (k : G × G).2) * ((k' : G × G).1⁻¹ * (k' : G × G).2) := by
        rw [← (exists_apply_one_eq hker k).choose_spec, ← apply_one_mul_comm hμ₁, mul_assoc]

include hμ₁ in
private theorem apply_one_sameFrameCharacter (k : sameFrameSubgroup ρ) :
    μ (1, sameFrameCharacter hμ₁ hker hι k) = (k : G × G).1⁻¹ * (k : G × G).2 :=
  (exists_apply_one_eq hker k).choose_spec

private theorem continuous_sameFrameCharacter [IsTopologicalGroup G] :
    Continuous (sameFrameCharacter hμ₁ hker hι) :=
  hι.continuous_iff.2 <| by
    simp only [Function.comp_def, apply_one_sameFrameCharacter]
    fun_prop

end Character

/-! ### The twist by the difference bundle -/

section Comparison

variable [IsTopologicalGroup G] {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {μ : G × H →* G} {s t : OrthonormalFrameLift F E n G ρ}
  [FiberBundle (sameFrameSubgroup ρ) (SameFrameFiber s t)]
  [PrincipalBundle (sameFrameSubgroup ρ) (SameFrameFiber s t)]
  (hμ : Continuous μ) (hρμ : ρ.comp μ = ρ.comp (MonoidHom.fst G H))
  (hρn : ∀ g v, ‖WithLp.toLp 2 (ρ g v)‖ = ‖WithLp.toLp 2 v‖)
  (hρc : ∀ v, Continuous fun g ↦ ρ g v)
  (hμ₁ : μ.comp (MonoidHom.inl G H) = MonoidHom.id G) (hker : ∀ g, ρ g = 1 → ∃ h, μ (1, h) = g)
  (hι : IsEmbedding fun h ↦ μ (1, h))

variable (s t) in
/-- The **difference bundle** of `s` and `t`: the extension of the bundle of pairs with the same
frame along its character to `H`. Its point `[r, h]` over `x` records the pair `r = (p, p')` of
points of `s` and `t` with the same frame, up to `[r • k, h] = [r, χ k * h]`. -/
private abbrev differenceBundle : X → Type w :=
  Extend (SameFrameFiber s t) (sameFrameCharacter hμ₁ hker hι)
    (continuous_sameFrameCharacter hμ₁ hker hι)

/-- The **comparison map** from the fibre product of `s` with the difference bundle to `t`:
`(p, [r, h]) ↦ r₂ • (r₁⁻¹ p) μ (1, h)`, for a chosen representative `[r, h]`, where `r₁⁻¹ p` is
the element of `G` carrying `r₁` to `p` (`TauCeti.OrthonormalFrameLift.twistMap_mk`). -/
private def twistMap {x : X} (z : FiberProd s.P (differenceBundle s t hμ₁ hker hι) x) : t.P x :=
  op (division G (Extend.exists_mk z.snd).choose.val.fst z.fst *
      μ (1, (Extend.exists_mk z.snd).choose_spec.choose)) •
    (Extend.exists_mk z.snd).choose.val.snd

private theorem twistMap_mk {x : X} (p : s.P x) (r : SameFrameFiber s t x) (h : H) :
    twistMap hμ₁ hker hι (FiberProd.mk p (Extend.mk _ _ r h)) =
      op (division G r.val.fst p * μ (1, h)) • r.val.snd := by
  set r' := (Extend.exists_mk (P := SameFrameFiber s t) (ρ := sameFrameCharacter hμ₁ hker hι)
    (hρ := continuous_sameFrameCharacter hμ₁ hker hι) (Extend.mk _ _ r h)).choose
  set h' := (Extend.exists_mk (P := SameFrameFiber s t) (ρ := sameFrameCharacter hμ₁ hker hι)
    (hρ := continuous_sameFrameCharacter hμ₁ hker hι) (Extend.mk _ _ r h)).choose_spec.choose
  have he : Extend.mk _ _ r' h' = Extend.mk (sameFrameCharacter hμ₁ hker hι)
      (continuous_sameFrameCharacter hμ₁ hker hι) r h :=
    (Extend.exists_mk (Extend.mk _ _ r h)).choose_spec.choose_spec
  rw [Extend.mk_eq_mk_iff] at he
  -- `r = r' • k` for `k = (g, g')` with `ρ g = ρ g'`, and `μ (1, χ k) = g⁻¹ * g'`.
  set k := division (sameFrameSubgroup ρ) r' r
  have hk : op k • r' = r := smul_division r' r
  have hc := apply_one_sameFrameCharacter hμ₁ hker hι k
  have hcomm : (k : G × G).2 * (k : G × G).1⁻¹ = (k : G × G).1⁻¹ * (k : G × G).2 := by
    have h₁ := apply_one_mul_comm hμ₁ (sameFrameCharacter hμ₁ hker hι k) (k : G × G).1⁻¹
    rw [hc, mul_assoc] at h₁
    exact mul_left_cancel h₁
  have hmul (a b : H) : μ (1, a * b) = μ (1, a) * μ (1, b) := by
    rw [← map_mul, Prod.mk_mul_mk, one_mul]
  change op (division G r'.val.fst p * μ (1, h')) • r'.val.snd = _
  rw [← hk, SameFrameFiber.val_smul, FiberProd.fst_smul, FiberProd.snd_smul, unop_op,
    division_smul_left, smul_smul, ← op_mul, he, hmul, hc]
  congr 2
  -- `D (g⁻¹ g') M = g' (g⁻¹ D M)`, as `g⁻¹ g'` is central.
  simp only [unop_op]
  set D := division G r'.val.fst p
  have hcen := apply_one_mul_comm hμ₁ (sameFrameCharacter hμ₁ hker hι k) D
  rw [hc] at hcen
  calc D * ((k : G × G).1⁻¹ * (k : G × G).2 * μ (1, h))
      = ((k : G × G).1⁻¹ * (k : G × G).2 * D) * μ (1, h) := by rw [hcen]; group
    _ = ((k : G × G).2 * (k : G × G).1⁻¹) * D * μ (1, h) := by rw [hcomm]
    _ = (k : G × G).2 * ((k : G × G).1⁻¹ * D * μ (1, h)) := by group

/-- Every point of the difference bundle is `[r, h]` for any given `r` over its base point. -/
private theorem twistMap_eq_of_inl {x : X} (p : s.P x)
    (q : differenceBundle s t hμ₁ hker hι x) (r : SameFrameFiber s t x) :
    twistMap hμ₁ hker hι (FiberProd.mk p q) =
      op (division G r.val.fst p *
        μ (1, division H (Extend.inl _ (continuous_sameFrameCharacter hμ₁ hker hι) r) q)) •
        r.val.snd := by
  conv_lhs => rw [← smul_division (G := H) (Extend.inl _ _ r) q, Extend.smul_inl]
  exact twistMap_mk hμ₁ hker hι p r _

/-- The comparison map is equivariant along `μ`. -/
private theorem twistMap_smul {x : X} (z : FiberProd s.P (differenceBundle s t hμ₁ hker hι) x)
    (g : G × H) :
    twistMap hμ₁ hker hι (op g • z) = op (μ g) • twistMap hμ₁ hker hι z := by
  obtain ⟨r, h, hz⟩ := Extend.exists_mk z.snd
  rw [← FiberProd.mk_fst_snd z, ← hz, ← Prod.mk.eta (p := g), FiberProd.op_smul_mk, Extend.smul_mk,
    twistMap_mk, twistMap_mk, smul_smul, ← op_mul, division_smul_right, apply_eq_mul hμ₁ g.1]
  congr 2
  have hsplit : μ (1, h * g.2) = μ (1, h) * μ (1, g.2) := by
    rw [← map_mul, Prod.mk_mul_mk, one_mul]
  rw [hsplit]
  simp only [mul_assoc]
  rw [← mul_assoc g.1, ← apply_one_mul_comm hμ₁ h g.1, mul_assoc]

include hρμ in
/-- The comparison map preserves frames: the frame of its value at `(p, q)` is the frame of
`p`. -/
private theorem frameAt_twistMap {x : X} (z : FiberProd s.P (differenceBundle s t hμ₁ hker hι) x) :
    t.frameAt (twistMap hμ₁ hker hι z) = s.frameAt z.fst := by
  obtain ⟨r, h, hz⟩ := Extend.exists_mk z.snd
  rw [← FiberProd.mk_fst_snd z, ← hz, twistMap_mk, FiberProd.fst_mk]
  conv_rhs => rw [← smul_division (G := G) r.val.fst z.fst]
  refine (frameAt_smul_eq_frameAt_smul_iff s t r.property _ _).2 ?_
  rw [map_mul, map_apply_one hρμ, mul_one]

include hμ in
/-- The comparison map is continuous on total spaces. -/
private theorem continuous_twistMap :
    Continuous fun z : TotalSpace (G × H) (FiberProd s.P (differenceBundle s t hμ₁ hker hι)) ↦
      (⟨z.proj, twistMap hμ₁ hker hι z.snd⟩ : TotalSpace G t.P) := by
  refine continuous_iff_continuousAt.2 fun z₀ ↦ ?_
  -- A local section `r` of the pairs with the same frame near the base point of `z₀`.
  let e := trivializationAt (sameFrameSubgroup ρ) (SameFrameFiber s t) z₀.proj
  have (y : X) : Nonempty (SameFrameFiber s t y) :=
    ⟨(FiberBundle.homeomorphAt (sameFrameSubgroup ρ) (SameFrameFiber s t) y).symm 1⟩
  let r : ∀ y, SameFrameFiber s t y := fun y ↦ e.symm y 1
  have hr : ContinuousOn (fun y ↦ TotalSpace.mk' (sameFrameSubgroup ρ) y (r y)) e.baseSet :=
    e.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hy ↦ ⟨hy, mem_univ _⟩
  have hr' : ContinuousOn
      (fun y ↦ TotalSpace.mk' (G × G) (E := FiberProd s.P t.P) y (r y).val) e.baseSet :=
    continuous_induced_dom.comp_continuousOn hr
  set V := TotalSpace.proj ⁻¹' e.baseSet
  have hproj : Continuous fun z : TotalSpace (G × H)
      (FiberProd s.P (differenceBundle s t hμ₁ hker hι)) ↦ z.proj :=
    FiberBundle.continuous_proj (G × H) _
  have hV : IsOpen V := e.open_baseSet.preimage hproj
  have hmaps : MapsTo (fun z : TotalSpace (G × H)
      (FiberProd s.P (differenceBundle s t hμ₁ hker hι)) ↦ z.proj) V e.baseSet := fun _ hz ↦ hz
  -- In terms of `r`, the comparison map is a combination of continuous maps on `V`.
  have hfst : ContinuousOn (fun z : TotalSpace (G × H)
      (FiberProd s.P (differenceBundle s t hμ₁ hker hι)) ↦
        TotalSpace.mk' G z.proj (r z.proj).val.fst) V :=
    (FiberProd.continuous_totalSpaceMk_fst.comp_continuousOn hr').comp hproj.continuousOn hmaps
  have hsnd : ContinuousOn (fun z : TotalSpace (G × H)
      (FiberProd s.P (differenceBundle s t hμ₁ hker hι)) ↦
        TotalSpace.mk' G z.proj (r z.proj).val.snd) V :=
    (FiberProd.continuous_totalSpaceMk_snd.comp_continuousOn hr').comp hproj.continuousOn hmaps
  have hinl : ContinuousOn (fun z : TotalSpace (G × H)
      (FiberProd s.P (differenceBundle s t hμ₁ hker hι)) ↦
        TotalSpace.mk' H z.proj (Extend.inl _ (continuous_sameFrameCharacter hμ₁ hker hι)
          (r z.proj))) V :=
    ((Extend.continuous_inl _ _ _).comp_continuousOn hr).comp hproj.continuousOn hmaps
  have hD : ContinuousOn (fun z : TotalSpace (G × H)
      (FiberProd s.P (differenceBundle s t hμ₁ hker hι)) ↦
        division G (r z.proj).val.fst z.snd.fst) V :=
    hfst.division FiberProd.continuous_totalSpaceMk_fst.continuousOn
  have hM : ContinuousOn (fun z : TotalSpace (G × H)
      (FiberProd s.P (differenceBundle s t hμ₁ hker hι)) ↦
        μ (1, division H (Extend.inl _ (continuous_sameFrameCharacter hμ₁ hker hι) (r z.proj))
          z.snd.snd)) V :=
    hμ.comp_continuousOn
      (continuousOn_const.prodMk (hinl.division FiberProd.continuous_totalSpaceMk_snd.continuousOn))
  refine ((hsnd.totalSpaceMk_smul (hD.mul hM)).continuousAt
    (hV.mem_nhds (mem_baseSet_trivializationAt _ _ _))).congr
    (Filter.Eventually.of_forall fun z ↦ ?_)
  exact congrArg (TotalSpace.mk' G z.proj)
    (twistMap_eq_of_inl hμ₁ hker hι z.snd.fst z.snd.snd (r z.proj)).symm

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]

/-- **The twist by the difference bundle is equivalent to `t`**, by `[(p, q), a] ↦ φ (p, q) • a`
for the comparison map `φ`. -/
private def twistDifferenceEquiv :
    (s.twist (differenceBundle s t hμ₁ hker hι) μ hμ hρμ hρn hρc).Equiv t :=
  (s.fiberProd H (differenceBundle s t hμ₁ hker hι)).extendEquivOfEquivariant μ hμ hρμ hρn hρc t
    (fun _ z ↦ twistMap hμ₁ hker hι z) (fun _ z g ↦ twistMap_smul hμ₁ hker hι z g)
    (continuous_twistMap hμ hμ₁ hker hι) fun x z ↦ (toFrame_mk t _).trans <|
      (congrArg (fun φ ↦ (⟨x, φ⟩ : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin n))))
        (frameAt_twistMap hρμ hμ₁ hker hι z)).trans (toFrame_mk s z.fst).symm

end Comparison

/-! ### Twisting preserves the induced orientation -/

section Orientation

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousMul G] {H : Type w} [Group H] [TopologicalSpace H]

public section

/-- If `G` acts by transformations of positive determinant, **twisting preserves the induced
orientation**: the twist of `s` by a principal `H`-bundle `Q` induces the same orientation of each
fibre as `s`, since the frame of `[(p, q), 1]` is the frame of `p`. So twisting acts on the lifts
inducing a given orientation. -/
theorem fiberOrientation_twist (hρ : ∀ g, 0 < (LinearEquiv.det (ρ g) : ℝ))
    (s : OrthonormalFrameLift F E n G ρ) (Q : X → Type w) [TopologicalSpace (TotalSpace H Q)]
    [∀ x, TopologicalSpace (Q x)] [FiberBundle H Q] [∀ x, MulAction Hᵐᵒᵖ (Q x)]
    [PrincipalBundle H Q] (μ : G × H →* G) (hμ : Continuous μ)
    (hρμ : ρ.comp μ = ρ.comp (MonoidHom.fst G H))
    (hρn : ∀ g v, ‖WithLp.toLp 2 (ρ g v)‖ = ‖WithLp.toLp 2 v‖)
    (hρc : ∀ v, Continuous fun g ↦ ρ g v)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) (x : X) :
    (s.twist Q μ hμ hρμ hρn hρc).fiberOrientation o x = s.fiberOrientation o x := by
  obtain ⟨p⟩ := s.nonempty_P x
  obtain ⟨q⟩ : Nonempty (Q x) := ⟨(FiberBundle.homeomorphAt H Q x).symm 1⟩
  let z : (s.twist Q μ hμ hρμ hρn hρc).P x := Extend.inl μ hμ (FiberProd.mk p q)
  have hframe : (s.twist Q μ hμ hρμ hρn hρc).frameAt z = s.frameAt p :=
    OrthonormalFrameBundle.mk_eq_mk_iff.1 <|
      ((s.twist Q μ hμ hρμ hρn hρc).toFrame_mk z).symm.trans <|
        (toFrame_twist_inl s μ hμ hρμ hρn hρc x p q).trans (s.toFrame_mk p)
  rw [(s.twist Q μ hμ hρμ hρn hρc).fiberOrientation_eq_map_frameAt hρ o z, hframe,
    s.fiberOrientation_eq_map_frameAt hρ o p]

end

end Orientation

/-! ### Transitivity -/

section Transitive

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsTopologicalGroup G] {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

public section

/-- **Locally equivalent lifts differ by a twist.** Let `μ : G × H →* G` satisfy `μ (g, 1) = g`,
and let `μ (1, ·)` be a topological embedding of the topological group `H` onto the kernel of `ρ`.
Let `s` and `t` be lifts that are locally equivalent: near every point they have continuous local
sections with the same frames. Then `t` is equivalent to the twist of `s` by some principal
`H`-bundle `Q`. -/
theorem exists_twist_equiv_of_forall_exists_continuousOn (s t : OrthonormalFrameLift F E n G ρ)
    (μ : G × H →* G) (hμ : Continuous μ) (hρμ : ρ.comp μ = ρ.comp (MonoidHom.fst G H))
    (hρn : ∀ g v, ‖WithLp.toLp 2 (ρ g v)‖ = ‖WithLp.toLp 2 v‖)
    (hρc : ∀ v, Continuous fun g ↦ ρ g v) (hμ₁ : μ.comp (MonoidHom.inl G H) = MonoidHom.id G)
    (hker : ∀ g, ρ g = 1 → ∃ h, μ (1, h) = g) (hι : IsEmbedding fun h ↦ μ (1, h))
    (hloc : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ (p : ∀ y, s.P y) (p' : ∀ y, t.P y),
      ContinuousOn (fun y ↦ TotalSpace.mk' G y (p y)) U ∧
      ContinuousOn (fun y ↦ TotalSpace.mk' G y (p' y)) U ∧
      ∀ y ∈ U, t.toFrame ⟨y, p' y⟩ = s.toFrame ⟨y, p y⟩) :
    ∃ (Q : X → Type w) (_ : TopologicalSpace (TotalSpace H Q)) (_ : ∀ x, TopologicalSpace (Q x))
      (_ : FiberBundle H Q) (_ : ∀ x, MulAction Hᵐᵒᵖ (Q x)) (_ : PrincipalBundle H Q),
      Nonempty ((s.twist Q μ hμ hρμ hρn hρc).Equiv t) := by
  have hS := isLocallyTrivialReduction_sameFramePoints (s := s) (t := t) fun x ↦ by
    obtain ⟨U, hU, hxU, p, p', hp, hp', hpp'⟩ := hloc x
    refine ⟨U, hU, hxU, p, p', hp, hp', fun y hy ↦ ?_⟩
    have h := hpp' y hy
    rw [toFrame_mk, toFrame_mk, OrthonormalFrameBundle.mk_eq_mk_iff] at h
    exact h
  let := sameFrameFiberBundle hS
  have := principalBundle_sameFrameFiber hS
  exact ⟨_, _, _, _, _, _, ⟨twistDifferenceEquiv hμ hρμ hρn hρc hμ₁ hker hι⟩⟩

end

end Transitive

end OrthonormalFrameLift

end TauCeti
