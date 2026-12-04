/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Twist

/-!
# Twisting by a principal bundle fixes a lift only when the bundle is trivial

Let `s` be a lift of the orthonormal frame bundle of a real vector bundle `E → X` along
`ρ : G →* GL(ℝⁿ)`, with principal `G`-bundle `P`, and let `Q` be a principal `H`-bundle over `X`.
Let `μ : G × H →* G` be a continuous homomorphism with `μ (g, 1) = g` and `ρ ∘ μ = ρ ∘ fst`, so
that `ι h = μ (1, h)` is a central homomorphism `H →* G` into the kernel of `ρ`, and the twist
`s.twist Q μ` (`TauCeti.OrthonormalFrameLift.twist`) has principal bundle `(P ×_X Q) ×_μ G`.

Suppose that `ι` is a topological embedding onto the whole kernel of `ρ`: this holds for the
central signs `ℤ/2 → Spin(n)` of a Spin structure (`TauCeti.SpinStructure.twist`). Then an
equivalence `φ : s.twist Q μ ≃ s` of lifts trivializes `Q`
(`TauCeti.OrthonormalFrameLift.Equiv.equivTrivialOfTwist`). Indeed, for `p ∈ P x` and `q ∈ Q x`
the point `φ [(p, q), 1]` has the frame of `p`, so it is `p • ι (ψ q)` for a unique `ψ q ∈ H`
(`TauCeti.OrthonormalFrameLift.Equiv.toEquiv_twist_inl`). Since `ι` is central, `ψ q` does not
depend on `p`; it is equivariant, `ψ (q • h) = ψ q * h`, and continuous, being read off from the
division map of `P` against a continuous local section. Hence `q ↦ ψ q` is an equivalence of `Q`
with the trivial principal `H`-bundle (`TauCeti.PrincipalBundle.Equiv.ofEquivariant`).

Conversely, twisting by the trivial bundle changes nothing
(`TauCeti.OrthonormalFrameLift.twistTrivialEquiv`), so `s.twist Q μ` is equivalent to `s` if and
only if `Q` is trivial (`TauCeti.OrthonormalFrameLift.nonempty_twist_equiv_iff`). For Spin
structures this says that the action of the double covers of the base on Spin structures by
twisting has trivial stabilizers: it is free on equivalence classes.

## Main definitions

* `TauCeti.OrthonormalFrameLift.Equiv.equivTrivialOfTwist`: the trivialization of `Q` induced by
  an equivalence of lifts `s.twist Q μ ≃ s`.

## Main results

* `TauCeti.OrthonormalFrameLift.Equiv.toEquiv_twist_inl`: such an equivalence sends `[(p, q), 1]`
  to `p • μ (1, ψ q)`, where `ψ` is the induced trivialization.
* `TauCeti.OrthonormalFrameLift.nonempty_twist_equiv_iff`: `s.twist Q μ` is equivalent to `s` if
  and only if `Q` is equivalent to the trivial principal `H`-bundle.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §1, Theorem 1.7.
* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, 3rd ed., World Scientific, 2020,
  Remark 12.2.28.
-/

public section

open Bundle MulOpposite Topology TauCeti.PrincipalBundle

universe w

namespace TauCeti

namespace OrthonormalFrameLift

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type w} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)}
  (s : OrthonormalFrameLift F E n G ρ) {H : Type w} [Group H] [TopologicalSpace H]
  {Q : X → Type w} [TopologicalSpace (TotalSpace H Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle H Q] [∀ x, MulAction Hᵐᵒᵖ (Q x)] [PrincipalBundle H Q]
  (μ : G × H →* G) (hμ : Continuous μ) (hρμ : ρ.comp μ = ρ.comp (MonoidHom.fst G H))
  (hρn : ∀ g v, ‖WithLp.toLp 2 (ρ g v)‖ = ‖WithLp.toLp 2 v‖)
  (hρc : ∀ v, Continuous fun g ↦ ρ g v)
  (hμ₁ : μ.comp (MonoidHom.inl G H) = MonoidHom.id G)
  (hι : IsEmbedding (μ.comp (MonoidHom.inr G H)))
  (hker : ρ.ker ≤ (μ.comp (MonoidHom.inr G H)).range)

namespace Equiv

variable {s μ hμ hρμ hρn hρc}

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] in
include hμ₁ in
/-- The elements `μ (1, h)` are central: `μ (1, h) g = g μ (1, h)`. -/
private theorem map_one_mul_comm (h : H) (g : G) : μ (1, h) * g = g * μ (1, h) :=
  (DFunLike.congr_fun hμ₁ g ▸ ((MonoidHom.commute_inl_inr g h).map μ).eq).symm

/-- The element of `G` carrying `p` to the image under `φ` of `[(p, q), 1]`. -/
private noncomputable def twistDivision (φ : (s.twist Q μ hμ hρμ hρn hρc).Equiv s) {x : X}
    (p : s.P x) (q : Q x) : G :=
  division G p (φ.toEquiv x (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)))

include hker in
/-- The point `φ [(p, q), 1]` has the frame of `p`, so it differs from `p` by an element of the
kernel of `ρ`, which is `μ (1, h)` for some `h`. -/
private theorem exists_map_eq_twistDivision (φ : (s.twist Q μ hμ hρμ hρn hρc).Equiv s) {x : X}
    (p : s.P x) (q : Q x) : ∃ h, μ (1, h) = twistDivision φ p q :=
  hker <| s.toFrame_smul_eq_toFrame_iff.1 <|
    (congrArg (fun r ↦ s.toFrame ⟨x, r⟩) (smul_division _ _)).trans
      ((φ.toFrame_map x _).trans (s.toFrame_twist_inl μ hμ hρμ hρn hρc x p q))

include hμ₁ hker in
/-- Moving `(p, q)` by `(g, h)` multiplies `twistDivision φ p q` by `μ (1, h)`: the factor `g`
cancels because `twistDivision φ p q` is central. -/
private theorem twistDivision_smul (φ : (s.twist Q μ hμ hρμ hρn hρc).Equiv s) {x : X}
    (p : s.P x) (q : Q x) (g : G) (h : H) :
    twistDivision φ (op g • p) (op h • q) = twistDivision φ p q * μ (1, h) := by
  obtain ⟨k, hk⟩ := exists_map_eq_twistDivision hker φ p q
  have hg : μ (g, h) = g * μ (1, h) := by
    have hg₁ : μ (g, 1) = g := DFunLike.congr_fun hμ₁ g
    rw [← hg₁, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul, hg₁]
  -- `[(p • g, q • h), 1] = [(p, q), 1] • μ (g, h)`, and `φ` is equivariant.
  have hφ : φ.toEquiv x (Extend.inl μ hμ (P := (s.fiberProd H Q).P)
      (FiberProd.mk (op g • p) (op h • q))) =
        op (μ (g, h)) • φ.toEquiv x (Extend.inl μ hμ (P := (s.fiberProd H Q).P)
          (FiberProd.mk p q)) :=
    (congrArg (φ.toEquiv x) (Extend.inl_smul μ hμ (P := (s.fiberProd H Q).P)
      (FiberProd.mk p q) (g, h))).trans (φ.map_smul x _ _)
  rw [twistDivision, hφ, division_smul_left, division_smul_right, ← twistDivision, ← hk, hg]
  simp only [← mul_assoc]
  rw [← map_one_mul_comm hμ₁ k g⁻¹, inv_mul_cancel_right]

/-- The function `ψ : Q x → H` with `φ [(p, q), 1] = p • μ (1, ψ q)`, computed at a fixed point
of `P x`. -/
private noncomputable def twistSign (φ : (s.twist Q μ hμ hρμ hρn hρc).Equiv s) (x : X)
    (q : Q x) : H :=
  (exists_map_eq_twistDivision hker φ (Classical.arbitrary (s.P x)) q).choose

include hμ₁ in
private theorem map_twistSign (φ : (s.twist Q μ hμ hρμ hρn hρc).Equiv s) {x : X} (p : s.P x)
    (q : Q x) : μ (1, twistSign hker φ x q) = twistDivision φ p q := by
  have h := twistDivision_smul hμ₁ hker φ (Classical.arbitrary (s.P x)) q
    (division G (Classical.arbitrary (s.P x)) p) 1
  rw [smul_division, op_one, one_smul, Prod.mk_one_one, map_one, mul_one] at h
  exact (exists_map_eq_twistDivision hker φ _ q).choose_spec.trans h.symm

include hμ₁ hι in
private theorem twistSign_smul (φ : (s.twist Q μ hμ hρμ hρn hρc).Equiv s) (x : X) (q : Q x)
    (h : H) : twistSign hker φ x (op h • q) = twistSign hker φ x q * h := by
  set p₀ := Classical.arbitrary (s.P x)
  have h₁ := twistDivision_smul hμ₁ hker φ p₀ q 1 h
  rw [op_one, one_smul] at h₁
  refine hι.injective ?_
  simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.inr_apply]
  rw [map_twistSign hμ₁ hker φ p₀, h₁, ← map_twistSign hμ₁ hker φ p₀, ← map_mul, Prod.mk_mul_mk,
    one_mul]

include hμ₁ hι in
private theorem continuous_twistSign (φ : (s.twist Q μ hμ hρμ hρn hρc).Equiv s) :
    Continuous fun q : TotalSpace H Q ↦ twistSign hker φ q.proj q.snd := by
  refine hι.continuous_iff.2 (continuous_iff_continuousAt.2 fun q₀ ↦ ?_)
  -- Near `q₀`, read `μ (1, ψ q)` off the division map against a continuous local section `σ`
  -- of `P`, through `μ (1, ψ q) = division (σ x) (φ [(σ x, q), 1])`.
  set e := trivializationAt G s.P q₀.proj
  have hσ : ContinuousAt (fun q : TotalSpace H Q ↦ TotalSpace.mk' G q.proj (e.symm q.proj 1))
      q₀ := (e.continuousAt_totalSpaceMk_symm (mem_baseSet_trivializationAt G s.P q₀.proj) 1).comp
    (FiberBundle.continuous_proj H Q).continuousAt
  have hz : ContinuousAt (fun q : TotalSpace H Q ↦ TotalSpace.mk' (G × H)
      (E := FiberProd s.P Q) q.proj (FiberProd.mk (e.symm q.proj 1) q.snd)) q₀ :=
    FiberProd.isInducing_diag.continuousAt_iff.2 (hσ.prodMk continuousAt_id)
  have hφz := φ.continuous_toFun.continuousAt.comp
    ((Extend.continuous_inl (s.fiberProd H Q).P μ hμ).continuousAt.comp hz)
  refine (hσ.division (q := fun q : TotalSpace H Q ↦ φ.toEquiv q.proj
    (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk (e.symm q.proj 1) q.snd)))
    hφz).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
  exact map_twistSign hμ₁ hker φ _ q.snd

/-- **An equivalence `s.twist Q μ ≃ s` trivializes `Q`.** If `μ (g, 1) = g` and `h ↦ μ (1, h)` is
a topological embedding of `H` onto the kernel of `ρ`, an equivalence of lifts
`φ : s.twist Q μ ≃ s` induces an equivalence of `Q` with the trivial principal `H`-bundle: it
sends `q ∈ Q x` to the unique `ψ q ∈ H` with `φ [(p, q), 1] = p • μ (1, ψ q)` for one, equivalently
every, `p ∈ P x` (`TauCeti.OrthonormalFrameLift.Equiv.toEquiv_twist_inl`). -/
noncomputable def equivTrivialOfTwist [IsTopologicalGroup H]
    (φ : (s.twist Q μ hμ hρμ hρn hρc).Equiv s) :
    PrincipalBundle.Equiv H Q (Bundle.Trivial X H) :=
  PrincipalBundle.Equiv.ofEquivariant (twistSign hker φ) (twistSign_smul hμ₁ hι hker φ)
    ((Bundle.Trivial.homeomorphProd X H).symm.continuous.comp
      ((FiberBundle.continuous_proj H Q).prodMk (continuous_twistSign hμ₁ hι hker φ)))

/-- **The equivalence `φ : s.twist Q μ ≃ s` in terms of the trivialization `ψ` of `Q` it induces**:
`φ [(p, q), 1] = p • μ (1, ψ q)`. -/
theorem toEquiv_twist_inl [IsTopologicalGroup H] (φ : (s.twist Q μ hμ hρμ hρn hρc).Equiv s)
    (x : X) (p : s.P x) (q : Q x) :
    φ.toEquiv x (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)) =
      op (μ (1, (φ.equivTrivialOfTwist hμ₁ hι hker).toEquiv x q)) • p := by
  have hψ : (φ.equivTrivialOfTwist hμ₁ hι hker).toEquiv x q = twistSign hker φ x q :=
    PrincipalBundle.Equiv.ofEquivariant_toEquiv_apply _ _ _ q
  rw [hψ, map_twistSign hμ₁ hker φ p]
  exact (smul_division p _).symm

end Equiv

include hμ₁ hι hker in
/-- **Twisting by a principal bundle fixes a lift exactly when the bundle is trivial.** If
`μ (g, 1) = g` and `h ↦ μ (1, h)` is a topological embedding of `H` onto the kernel of `ρ`, the
twist `s.twist Q μ` is equivalent to `s` if and only if `Q` is equivalent to the trivial principal
`H`-bundle. -/
theorem nonempty_twist_equiv_iff [IsTopologicalGroup H] :
    Nonempty ((s.twist Q μ hμ hρμ hρn hρc).Equiv s) ↔
      Nonempty (PrincipalBundle.Equiv H Q (Bundle.Trivial X H)) :=
  ⟨fun ⟨φ⟩ ↦ ⟨φ.equivTrivialOfTwist hμ₁ hι hker⟩, fun ⟨ψ⟩ ↦
    ⟨(twistEquiv μ hμ hρμ hρn hρc (Equiv.refl s) ψ).trans
      (s.twistTrivialEquiv μ hμ hρμ hρn hρc hμ₁)⟩⟩

end OrthonormalFrameLift

end TauCeti
