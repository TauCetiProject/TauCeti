/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.Fiber
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Twist
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Twist.Free
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Twist.Tensor
public import TauCeti.Topology.VectorBundle.SpinStructure.Basic

/-!
# Twisting a `Spinᶜ` structure by a principal `U(1)`-bundle

Let `s` be a `Spinᶜ` structure of rank `n ≥ 1` on a real vector bundle `V` with fibre inner
products, with principal `Spinᶜ(n)`-bundle `P`, and let `L` be a principal `U(1)`-bundle over the
same base. The **twist** `s.twist L` (`TauCeti.SpinCStructure.twist`) is the `Spinᶜ` structure
with principal bundle

`P ⊗ L = (P ×_X L) ×_μ Spinᶜ(n)`,

the twist of lifts of the orthonormal frame bundle (`TauCeti.OrthonormalFrameLift.twist`) along
the multiplication by the central circle `μ : Spinᶜ(n) × U(1) → Spinᶜ(n)`, `([s, z], w) ↦ [s, z w]`
(`CliffordAlgebra.spinCGroup.mulCircle`): the extension of structure group of the fibre product
`P ×_X L` along `μ`. Since the central circle acts trivially on frames, the frame of `[(p, l), a]`
is the frame of `p` composed with the rotation of `a`
(`TauCeti.OrthonormalFrameLift.toFrame_twist_mk`). Equivalently, `P ⊗ L` is the quotient of
`P ×_X L` by the circle acting by `(p, l) • w = (p • [1, w], l • w⁻¹)`.

The general twist provides the rest of the API: twisting is functorial in `s` and in `L`
(`TauCeti.OrthonormalFrameLift.twistEquiv`), so the equivalence class of `s.twist L` depends only on
the equivalence class of `s` and the isomorphism class of `L`, and it commutes with pullback
(`TauCeti.OrthonormalFrameLift.twistPullbackEquiv`). Twisting by the trivial bundle changes nothing
(`TauCeti.SpinCStructure.twistTrivialEquiv`): `[(p, w), a] ↦ p • [1, w] a`. Twisting by `L` and
then by `L'` is twisting by the tensor product `L ⊗ L'` (`TauCeti.PrincipalBundle.Tensor`)
(`TauCeti.SpinCStructure.twistTwistTensorEquiv`).

This is the action of the isomorphism classes of complex line bundles on the equivalence classes
of `Spinᶜ` structures. The stabilizer of every class is the class of the trivial bundle: the twist
`s.twist L` is equivalent to `s` exactly when `L` has a global trivialization
(`TauCeti.SpinCStructure.nonempty_twist_equiv_self_iff`), because the kernel of the rotation
homomorphism `Spinᶜ(n) → SO(n)` is exactly the central circle. Twisting preserves the orientation
induced by `s` (`TauCeti.SpinCStructure.fiberOrientation_twist`), and, when the fibre norms are
continuous, on the classes of `Spinᶜ` structures inducing a fixed orientation the action is
moreover transitive (`TauCeti.SpinCStructure.exists_twist_equiv_iff_fiberOrientation_eq`, in
`TauCeti.Topology.VectorBundle.SpinStructure.Twist.Transitive`). The identification of the
isomorphism classes of complex line bundles with Čech `H²(X; ℤ)` for paracompact Hausdorff bases,
and with singular `H²(X; ℤ)` for CW complexes, is not proved here. Writing `E` for the Hermitian
line associated to `L`, the determinant line of `s.twist L` is that of `s` tensored with `E ⊗ E`,
and each half-spinor bundle is that of `s` tensored with `E`
(`TauCeti.SpinCStructure.determinantLineTwistEquiv`,
`TauCeti.SpinCStructure.halfSpinorBundleTwistEquiv`, in
`TauCeti.Topology.VectorBundle.SpinStructure.Twist.Spinor`).

## Main definitions

* `TauCeti.SpinCStructure.twist`: the twist of a `Spinᶜ` structure by a principal `U(1)`-bundle.
* `TauCeti.SpinCStructure.twistInl`: the canonical map `(p, l) ↦ [(p, l), 1]` from `P ×_X L` to
  the principal bundle of the twist, which is continuous
  (`TauCeti.SpinCStructure.continuous_twistInl`) and preserves frames
  (`TauCeti.SpinCStructure.frameAt_twist_twistInl`,
  `TauCeti.SpinCStructure.frameFiber_twist_twistInl`).
* `TauCeti.SpinCStructure.twistEquiv`: twists of equivalent `Spinᶜ` structures by equivalent bundles
  are equivalent.
* `TauCeti.SpinCStructure.twistTrivialEquiv`: the twist by the trivial bundle is equivalent to
  the `Spinᶜ` structure, by `[(p, w), 1] ↦ p • [1, w]`
  (`TauCeti.SpinCStructure.twistTrivialEquiv_toEquiv_twistInl_mk`).
* `TauCeti.SpinCStructure.twistTwistTensorEquiv`: `(s.twist L).twist L' ≃ s.twist (L ⊗ L')`.

## Main results

* `TauCeti.SpinCStructure.nonempty_twist_equiv_self_iff`: `s.twist L ≃ s` exactly when `L` is
  trivial.
* `TauCeti.SpinCStructure.fiberOrientation_twist`: twisting preserves the induced orientation.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
* D. A. Salamon, *Spin Geometry and Seiberg–Witten Invariants*, 1999, §5.2.
-/

public section

open Bundle MulOpposite CliffordAlgebra TauCeti.PrincipalBundle

namespace TauCeti

namespace SpinCStructure

variable {X : Type*} [TopologicalSpace X] {F : Type*} {V : X → Type}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F V]
  [VectorBundle ℝ F V] {n : ℕ} [NeZero n]
  (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

/-- The **twist of a `Spinᶜ` structure by a principal `U(1)`-bundle** `L`: the `Spinᶜ`
structure with principal bundle `(P ×_X L) ×_μ Spinᶜ(n)`, the twist of lifts
(`TauCeti.OrthonormalFrameLift.twist`) along multiplication by the central circle
`μ : ([s, z], w) ↦ [s, z w]`. The frame of `[(p, l), a]` is the frame of `p` composed with the
rotation of `a` (`TauCeti.OrthonormalFrameLift.toFrame_twist_mk`). It is reducible, so that the
general API of `TauCeti.OrthonormalFrameLift.twist` applies to it. -/
noncomputable abbrev twist (s : SpinCStructure F V n) : SpinCStructure F V n :=
  OrthonormalFrameLift.twist s L (spinCGroup.mulCircle _ hQ) (spinCGroup.continuous_mulCircle _ _)
    (spinCGroup.subtype_comp_toSpecialOrthogonal_comp_mulCircle _ _)
    spinCGroup.norm_toLp_toSpecialOrthogonal_apply spinCGroup.continuous_toSpecialOrthogonal_apply

variable {L} (s : SpinCStructure F V n)

variable (L) in
/-- The canonical map `(p, l) ↦ [(p, l), 1]` from the fibre product `P ×_X L` to the principal
bundle of the twist `s.twist L`. -/
noncomputable def twistInl (x : X) (z : FiberProd s.P L x) : (s.twist L).P x :=
  Extend.inl (spinCGroup.mulCircle _ hQ) (spinCGroup.continuous_mulCircle _ hQ) z

variable (L) in
/-- `s.twistInl L` sends `z` to the class `[z, 1]`. -/
theorem twistInl_def (x : X) (z : FiberProd s.P L x) :
    s.twistInl L x z =
      Extend.inl (spinCGroup.mulCircle _ hQ) (spinCGroup.continuous_mulCircle _ hQ) z :=
  (rfl)

variable (L) in
/-- The canonical map `(p, l) ↦ [(p, l), 1]` is continuous on total spaces. -/
theorem continuous_twistInl :
    Continuous fun z : TotalSpace (spinCGroup _ hQ × Circle) (FiberProd s.P L) ↦
      TotalSpace.mk' (spinCGroup _ hQ) (E := (s.twist L).P) z.proj (s.twistInl L z.proj z.snd) :=
  Extend.continuous_inl _ _ (spinCGroup.continuous_mulCircle _ hQ)

/-- The canonical map `(p, l) ↦ [(p, l), 1]` is equivariant along `μ (a, w) = a [1, w]`. -/
@[simp]
theorem twistInl_op_smul (x : X) (z : FiberProd s.P L x)
    (g : spinCGroup (realCliffordForm n 0) hQ × Circle) :
    s.twistInl L x (op g • z) = op (spinCGroup.mulCircle _ hQ g) • s.twistInl L x z := by
  rw [twistInl_def, twistInl_def]
  exact Extend.inl_smul _ _ z g

/-- The frame of `[(p, l), 1]` in the twist of a `Spinᶜ` structure is the frame of `p`. -/
@[simp]
theorem frameAt_twist_twistInl (x : X) (z : FiberProd s.P L x) :
    (s.twist L).frameAt (s.twistInl L x z) = s.frameAt z.fst := by
  rw [← FiberProd.mk_fst_snd z, FiberProd.fst_mk, twistInl_def]
  exact OrthonormalFrameLift.frameAt_twist_inl s _ _ _ _ _ z.fst z.snd

/-- The frame of `[(p, l), 1]` in the twist of a `Spinᶜ` structure is the frame of `p`, as a
point of the fibre of the frame bundle. -/
@[simp]
theorem frameFiber_twist_twistInl (x : X) (z : FiberProd s.P L x) :
    (s.twist L).frameFiber x (s.twistInl L x z) = s.frameFiber x z.fst := by
  refine OrthonormalFrameBundle.Fiber.ext ?_
  rw [OrthonormalFrameLift.frame_frameFiber, OrthonormalFrameLift.frame_frameFiber,
    frameAt_twist_twistInl]

/-- **Twisting preserves the induced orientation**: the twist of a `Spinᶜ` structure by a principal
`U(1)`-bundle induces the same orientation of every fibre. -/
@[simp]
theorem fiberOrientation_twist (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) (x : X) :
    (s.twist L).fiberOrientation o x = s.fiberOrientation o x :=
  OrthonormalFrameLift.fiberOrientation_twist s _ _ _ _ _ det_toSpecialOrthogonal_pos o x

/-- **Twisting is functorial**: equivalences `s ≃ t` of `Spinᶜ` structures and `L ≃ L'` of principal
`U(1)`-bundles induce an equivalence of twists, by `[(p, l), a] ↦ [(φ p, ψ l), a]`
(`TauCeti.OrthonormalFrameLift.twistEquiv`). -/
noncomputable abbrev twistEquiv {s t : SpinCStructure F V n} (φ : s.Equiv t) {L' : X → Type}
    [TopologicalSpace (TotalSpace Circle L')] [∀ x, TopologicalSpace (L' x)] [FiberBundle Circle L']
    [∀ x, MulAction Circleᵐᵒᵖ (L' x)] [PrincipalBundle Circle L']
    (ψ : PrincipalBundle.Equiv Circle L L') : (s.twist L).Equiv (t.twist L') :=
  OrthonormalFrameLift.twistEquiv _ _ _ _ _ φ ψ

/-- **Twisting by the trivial bundle changes nothing**: the twist of a `Spinᶜ` structure `s` by
the trivial principal `U(1)`-bundle is equivalent to `s`, by `[(p, w), a] ↦ p • [1, w] a`
(`TauCeti.OrthonormalFrameLift.twistTrivialEquiv_toEquiv_mk`). -/
noncomputable abbrev twistTrivialEquiv : (s.twist (Bundle.Trivial X Circle)).Equiv s :=
  OrthonormalFrameLift.twistTrivialEquiv s (spinCGroup.mulCircle _ hQ)
    (spinCGroup.continuous_mulCircle _ _)
    (spinCGroup.subtype_comp_toSpecialOrthogonal_comp_mulCircle _ _)
    spinCGroup.norm_toLp_toSpecialOrthogonal_apply spinCGroup.continuous_toSpecialOrthogonal_apply
    (spinCGroup.mulCircle_comp_inl _ _)

/-- The equivalence `s ⊗ (X × U(1)) ≃ s` sends `[(p, w), 1]` to `p • [1, w]`. -/
@[simp]
theorem twistTrivialEquiv_toEquiv_twistInl_mk (x : X) (p : s.P x) (w : Circle) :
    s.twistTrivialEquiv.toEquiv x
      (s.twistInl (Bundle.Trivial X Circle) x
        (FiberProd.mk (Q := Bundle.Trivial X Circle) p w)) =
      op (spinCGroup.ofCircle _ hQ w) • p := by
  rw [twistInl_def]
  refine (OrthonormalFrameLift.twistTrivialEquiv_toEquiv_inl _ _ _ _ _ _ _ x p w).trans ?_
  rw [spinCGroup.mulCircle_apply, one_mul]

variable (L) in
/-- **Twisting a `Spinᶜ` structure fixes it only by a trivial line**: the twist of a `Spinᶜ`
structure `s` by a principal `U(1)`-bundle `L` is equivalent to `s` exactly when `L` is trivial,
that is, has a global trivialization. This holds because the kernel of the rotation homomorphism
`Spinᶜ(n) → SO(n)` is exactly the central circle
(`CliffordAlgebra.spinCGroup.mem_ker_toSpecialOrthogonal_iff`); it is the case `μ = mulCircle` of
`TauCeti.OrthonormalFrameLift.nonempty_twist_equiv_self_iff`. So twisting by a nontrivial line
changes the `Spinᶜ` structure, also when the line has a torsion first Chern class. -/
theorem nonempty_twist_equiv_self_iff :
    Nonempty ((s.twist L).Equiv s) ↔ Nonempty (GlobalTrivialization Circle L) := by
  have hι : (fun w : Circle ↦ spinCGroup.mulCircle _ hQ (1, w)) = spinCGroup.ofCircle _ hQ :=
    funext fun w ↦ by rw [spinCGroup.mulCircle_apply, one_mul]
  refine OrthonormalFrameLift.nonempty_twist_equiv_self_iff s L (spinCGroup.mulCircle _ hQ)
    (spinCGroup.continuous_mulCircle _ _)
    (spinCGroup.subtype_comp_toSpecialOrthogonal_comp_mulCircle _ _)
    spinCGroup.norm_toLp_toSpecialOrthogonal_apply spinCGroup.continuous_toSpecialOrthogonal_apply
    (spinCGroup.mulCircle_comp_inl _ _) (fun g hg ↦ ?_) ?_
  · obtain ⟨w, rfl⟩ := (spinCGroup.mem_ker_toSpecialOrthogonal_iff _ hQ
      (nondegenerate_realCliffordForm n 0) g).1 (OneMemClass.coe_eq_one.1 hg)
    exact ⟨w, congrFun hι w⟩
  · rw [hι]
    exact ((spinCGroup.continuous_ofCircle _ hQ).isClosedEmbedding
      (spinCGroup.ofCircle_injective _ hQ)).isEmbedding

variable (L) in
/-- **Twisting twice is twisting by the tensor product**: for principal `U(1)`-bundles `L` and
`L'`, `(s.twist L).twist L' ≃ s.twist (L ⊗ L')`, by
`[([(p, l), 1], l'), 1] ↦ [(p, [(l, l'), 1]), 1]`
(`TauCeti.OrthonormalFrameLift.twistTwistTensorEquiv_toEquiv_inl`). -/
noncomputable abbrev twistTwistTensorEquiv (L' : X → Type)
    [TopologicalSpace (TotalSpace Circle L')] [∀ x, TopologicalSpace (L' x)]
    [FiberBundle Circle L'] [∀ x, MulAction Circleᵐᵒᵖ (L' x)] [PrincipalBundle Circle L'] :
    ((s.twist L).twist L').Equiv (s.twist (Tensor Circle L L')) :=
  OrthonormalFrameLift.twistTwistTensorEquiv s L L' (spinCGroup.mulCircle _ hQ)
    (spinCGroup.continuous_mulCircle _ _)
    (spinCGroup.subtype_comp_toSpecialOrthogonal_comp_mulCircle _ _)
    spinCGroup.norm_toLp_toSpecialOrthogonal_apply spinCGroup.continuous_toSpecialOrthogonal_apply
    -- the central circle acts: `(a [1, z]) [1, w] = a [1, z w]`
    (fun a z w ↦ by simp only [spinCGroup.mulCircle_apply, map_mul, mul_assoc])

end SpinCStructure

end TauCeti
