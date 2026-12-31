/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.HalfForm
public import TauCeti.RepresentationTheory.Heisenberg.Weil.Normalized
public import TauCeti.RepresentationTheory.SemidirectProduct

/-!
# The Weil–Heisenberg representation

Let `B : X × Y → k` be a pairing over a field `k` in which `2` is invertible, with symplectic form
`ω((x, y), (x', y')) = B x y' - B x' y` on `V = X × Y`. The symplectic group `Sp(V)` acts on the
Heisenberg group `H(V)` by `g · (t, v) = (t, g v)` (`LinearMap.BilinForm.heisenbergAction`), which
defines the semidirect product `H(V) ⋊ Sp(V)` with `(h, g) (h', g') = (h (g · h'), g g')`.

A homomorphism `W : Sp(V) → GL(X → K)` with Egorov covariance, `W(g) π(t, v) = π(t, g v) W(g)`
for the Schrödinger operators `π`, forms a covariant pair with the Schrödinger representation, so
`Ω(h, g) = π(h) W(g)` is a representation of `H(V) ⋊ Sp(V)` on `X → K`
(`LinearMap.weilHeisenberg`). It restricts to the Schrödinger representation on `H(V)`, to `W` on
`Sp(V)`, and the central elements `(t, 0)` act by `ψ(t)`. Applied to the normalized Weil
representation (`LinearMap.IsNormalizedWeil`), this is the **Weil–Heisenberg representation**
from which the representations of Heisenberg groups with symplectic symmetries in constructions of
types for `p`-adic groups are pulled back.

Over a finite field, the representation does not depend on the polarized model: if `e` is a
linear isometry from the symplectic space of `B` to that of a second perfect pairing `B'`, and
`T` intertwines the two Schrödinger models along `e`, then `T` intertwines the Weil–Heisenberg
representations along `(h, g) ↦ (e · h, e g e⁻¹)`, exactly and without a residual scalar on the
symplectic factor (`LinearMap.weilHeisenberg_congr`).

## References

* J. Fintzen and D. Schwein, *Construction of tame supercuspidal representations in arbitrary
  residue characteristic* (2025), arXiv:2501.18553, Construction 3.4.2.
* J. Fintzen, *Types for tame p-adic groups*, Ann. of Math. 193 (2021), proof of Lemma 7.10.
-/

public section

noncomputable section

open Multiplicative TauCeti
open LinearMap (BilinForm isometryGroup)
open LinearMap.BilinForm (Heisenberg heisenbergAction heisenbergEquivHalfForm)

attribute [local instance] trivialMulDistribMulAction

namespace LinearMap

section Defs

variable {k X Y K : Type*} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [CommSemiring K] [Invertible (2 : k)] (B : X →ₗ[k] Y →ₗ[k] k) (ψ : AddChar k K)
  (W : isometryGroup (B.polarizedForm - B.polarizedForm.flip) →* ((X → K) ≃ₗ[K] (X → K)))
  (hW : ∀ g p f, W g (B.schroedinger ψ K p f) =
    B.schroedinger ψ K ⟨p.left, ofAdd ((g : (X × Y) ≃ₗ[k] (X × Y)) p.right.toAdd)⟩ (W g f))

/-- **The Weil–Heisenberg representation** `Ω(h, g) = π(h) W(g)` of the semidirect product
`H(V) ⋊ Sp(V)` built from `LinearMap.BilinForm.heisenbergAction`, for the symplectic form
`ω((x, y), (x', y')) = B x y' - B x' y` on `V = X × Y`. Here `π` is the Schrödinger representation
of `H(V)` on `X → K` and `W` is any homomorphism from `Sp(V)` with Egorov covariance
`W(g) π(t, v) = π(t, g v) W(g)`, such as the normalized Weil representation
(`LinearMap.IsNormalizedWeil`). -/
def weilHeisenberg :
    Representation K (Heisenberg (B.polarizedForm - B.polarizedForm.flip) ⋊[heisenbergAction
      (B.polarizedForm - B.polarizedForm.flip)]
      isometryGroup (B.polarizedForm - B.polarizedForm.flip)) (X → K) :=
  Representation.semidirectProductLift
    ((B.schroedinger ψ K).comp
      (heisenbergEquivHalfForm (B.polarizedForm - B.polarizedForm.flip)).toMonoidHom)
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp W)
    fun g p ↦ LinearMap.ext fun f ↦ by simpa using hW g _ f

/-- The element `(h, g)` of `H(V) ⋊ Sp(V)` acts by `π(h) W(g)`. -/
@[simp]
theorem weilHeisenberg_apply
    (x : Heisenberg (B.polarizedForm - B.polarizedForm.flip) ⋊[heisenbergAction
      (B.polarizedForm - B.polarizedForm.flip)]
      isometryGroup (B.polarizedForm - B.polarizedForm.flip)) (f : X → K) :
    B.weilHeisenberg ψ W hW x f = B.schroedinger ψ K ⟨x.left.left, x.left.right⟩ (W x.right f) := by
  rw [weilHeisenberg, Representation.semidirectProductLift_apply, mul_apply_eq_comp,
    MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    BilinForm.heisenbergEquivHalfForm_apply,
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply, LinearEquiv.coe_toLinearMap]

/-- **The restriction to `H(V)` is the Schrödinger representation.** -/
@[simp]
theorem weilHeisenberg_inl (h : Heisenberg (B.polarizedForm - B.polarizedForm.flip)) :
    B.weilHeisenberg ψ W hW (SemidirectProduct.inl h) = B.schroedinger ψ K ⟨h.left, h.right⟩ := by
  rw [weilHeisenberg, Representation.semidirectProductLift_inl, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, BilinForm.heisenbergEquivHalfForm_apply]

/-- **The restriction to `Sp(V)` is `W`.** -/
@[simp]
theorem weilHeisenberg_inr (g : isometryGroup (B.polarizedForm - B.polarizedForm.flip)) :
    B.weilHeisenberg ψ W hW (SemidirectProduct.inr g) = (W g : Module.End K (X → K)) := by
  rw [weilHeisenberg, Representation.semidirectProductLift_inr, MonoidHom.comp_apply,
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply]

/-- The pullback of the Weil–Heisenberg representation to `H(V)` is the Schrödinger
representation. -/
theorem weilHeisenberg_comp_inl :
    (B.weilHeisenberg ψ W hW).comp SemidirectProduct.inl = (B.schroedinger ψ K).comp
      (heisenbergEquivHalfForm (B.polarizedForm - B.polarizedForm.flip)).toMonoidHom :=
  MonoidHom.ext fun h ↦ by simp

/-- The pullback of the Weil–Heisenberg representation to `Sp(V)` is `W`. -/
theorem weilHeisenberg_comp_inr :
    (B.weilHeisenberg ψ W hW).comp SemidirectProduct.inr =
      LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp W :=
  MonoidHom.ext fun g ↦ by
    rw [MonoidHom.comp_apply, weilHeisenberg_inr, MonoidHom.comp_apply,
      LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply]

/-- **The central character.** The central element `(t, 0)` of `H(V)` acts on the
Weil–Heisenberg representation by `ψ(t)`. -/
theorem weilHeisenberg_inl_inl (t : k) :
    B.weilHeisenberg ψ W hW (SemidirectProduct.inl (FactorSet.inl _ (ofAdd t))) =
      ψ t • LinearMap.id := by
  rw [weilHeisenberg_inl, ← schroedinger_inl B ψ K t]
  congr 1
  ext <;> simp

end Defs

section Transport

variable {k X Y X' Y' K : Type*} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y]
  [Module k Y] [AddCommGroup X'] [Module k X'] [AddCommGroup Y'] [Module k Y']
  [Finite k] [Finite X] [Field K] [CharZero K] [IsAlgClosed K] [Invertible (2 : k)]
  [Invertible (2 : K)] (B : X →ₗ[k] Y →ₗ[k] k) [B.IsPerfPair] (ψ : AddChar k K)
  {B' : X' →ₗ[k] Y' →ₗ[k] k} [B'.IsPerfPair]

/-- **Transport of the Weil–Heisenberg representation between polarized models.** Let `e` be a
linear isometry from the symplectic space of `B` to that of `B'`, and let `T` intertwine the
Schrödinger models of `B` and `B'` along `e`. Then `T` intertwines the Weil–Heisenberg
representations of the normalized Weil representations `W` and `W'` along
`(h, g) ↦ (e · h, e g e⁻¹)`, exactly, with no residual scalar on the symplectic factor. -/
theorem weilHeisenberg_congr (hψ : ψ ≠ 1)
    {W : isometryGroup (B.polarizedForm - B.polarizedForm.flip) →* ((X → K) ≃ₗ[K] (X → K))}
    (hW : B.IsNormalizedWeil ψ W)
    {W' : isometryGroup (B'.polarizedForm - B'.polarizedForm.flip) →* ((X' → K) ≃ₗ[K] (X' → K))}
    (hW' : B'.IsNormalizedWeil ψ W') (e : (X × Y) ≃ₗ[k] (X' × Y'))
    (he : ∀ v w, (B'.polarizedForm - B'.polarizedForm.flip) (e v) (e w) =
      (B.polarizedForm - B.polarizedForm.flip) v w)
    (T : (X → K) ≃ₗ[K] (X' → K))
    (hT : ∀ p f, T (B.schroedinger ψ K p f) =
      B'.schroedinger ψ K ⟨p.left, ofAdd (e p.right.toAdd)⟩ (T f))
    (x : Heisenberg (B.polarizedForm - B.polarizedForm.flip) ⋊[heisenbergAction
      (B.polarizedForm - B.polarizedForm.flip)]
      isometryGroup (B.polarizedForm - B.polarizedForm.flip)) (f : X → K) :
    T (B.weilHeisenberg ψ W hW.apply_schroedinger x f) =
      B'.weilHeisenberg ψ W' hW'.apply_schroedinger
        ⟨⟨x.left.left, ofAdd (e x.left.right.toAdd)⟩, LinearMap.isometryGroupCongr e he x.right⟩
        (T f) := by
  rw [weilHeisenberg_apply, weilHeisenberg_apply, hT, hW.apply_congr B ψ e he T hψ hW' hT]

end Transport

end LinearMap
