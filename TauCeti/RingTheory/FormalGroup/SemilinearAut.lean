/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Aut
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.RingTheory.FormalGroup.CoordinateChange.Basic
import TauCeti.RingTheory.FormalGroup.BaseChange

/-!
# Semilinear automorphisms of a formal group law

Let `F` be a formal group law over a commutative ring `R`. A *semilinear automorphism* of `F` is
a pair `(f, σ)` of a ring automorphism `σ` of `R` and an isomorphism of formal group laws
`f : σ^* F ≅ F`, where `σ^* F = F.map σ` applies `σ` to the coefficients of `F`. These pairs form
a group under `(f, σ) (g, τ) = (f ∘ σ^* g, σ τ)`, the automorphism group of the pair `(R, F)`.
When `R` is a perfect field of characteristic `p` and `F` has finite height, this is the
extended Morava stabilizer group `𝔾(R, F)`, which acts on the Lubin–Tate ring of `F` and, by the
Goerss–Hopkins–Miller theorem, on the Morava `E`-theory of `(R, F)`.

Isomorphisms of formal group laws over `R` are the formal coordinates `TauCeti.FormalCoordinate R`
acting by `φ • F = φ(F(φ⁻¹(X), φ⁻¹(Y)))` (`FormalGroup.smulIso`), and `RingAut R` acts on formal
coordinates by base change of coefficients. So the semilinear coordinate changes form the
semidirect product `FormalCoordinate R ⋊ RingAut R`, which acts on formal group laws by
`(φ, σ) • F = φ • σ^* F`, and the semilinear automorphisms of `F` are the stabilizer of `F`.

## Main definitions

* `TauCeti.FormalCoordinate.mapRingAut`: the action of `RingAut R` on formal coordinates by base
  change of coefficients.
* `TauCeti.SemilinearFormalCoordinate R`: the group `FormalCoordinate R ⋊ RingAut R` of semilinear
  coordinate changes, acting on `FormalGroup R` by `(φ, σ) • F = φ • F.map σ`.
* `FormalGroup.semilinearAutGroup F`: the stabilizer of `F` under this action, the group of
  semilinear automorphisms of `F`.
* `FormalGroup.semilinearAutGroupEquivSigma`: the semilinear automorphisms of `F` are exactly the
  pairs of a ring automorphism `σ` and an isomorphism of formal group laws `σ^* F ≅ F`.

## References

* P. G. Goerss, *Realizing families of Landweber exact homology theories*, §1.
* J. Lurie, *Elliptic Cohomology II: Orientations*, §5.
-/

public section

noncomputable section

namespace TauCeti

variable {R : Type*} [CommRing R]

namespace FormalCoordinate

variable (R) in
/-- Ring automorphisms of `R` act on formal coordinates over `R` by applying the automorphism to
every coefficient. -/
def mapRingAut : RingAut R →* MulAut (FormalCoordinate R) where
  toFun σ := (map (σ : R →+* R)).toMulEquiv (map (σ.symm : R →+* R))
    (MonoidHom.ext fun φ ↦ by simp [← map_comp])
    (MonoidHom.ext fun φ ↦ by simp [← map_comp])
  map_one' := MulEquiv.ext fun φ ↦ DFunLike.congr_fun (map_id (R := R)) φ
  map_mul' σ τ := MulEquiv.ext fun φ ↦ (map_comp (τ : R →+* R) (σ : R →+* R) φ)

/-- The automorphism of formal coordinates given by `σ` is base change along `σ`. -/
@[simp]
theorem mapRingAut_apply (σ : RingAut R) (φ : FormalCoordinate R) :
    mapRingAut R σ φ = map (σ : R →+* R) φ :=
  (rfl)

end FormalCoordinate

variable (R) in
/-- The group of semilinear formal coordinate changes over `R`: the semidirect product
`FormalCoordinate R ⋊ RingAut R`, with product `(φ, σ) (ψ, τ) = (φ ∘ σ(ψ), σ τ)`, where `σ(ψ)`
applies `σ` to the coefficients of `ψ`. It acts on formal group laws over `R` by
`(φ, σ) • F = φ • F.map σ`. -/
abbrev SemilinearFormalCoordinate : Type _ :=
  FormalCoordinate R ⋊[FormalCoordinate.mapRingAut R] RingAut R

/-- Semilinear coordinate changes act on formal group laws: `(φ, σ)` first applies `σ` to the
coefficients and then changes the coordinate by `φ`. -/
instance : MulAction (SemilinearFormalCoordinate R) (FormalGroup R) where
  smul g F := g.left • F.map (g.right : R →+* R)
  one_smul F := by
    -- The components of the identity are `1` and the identity ring automorphism, whose
    -- underlying ring homomorphism is `RingHom.id R` by definition.
    change (1 : FormalCoordinate R) • F.map (RingHom.id R) = F
    rw [FormalGroup.map_id, one_smul]
  mul_smul g h F := by
    -- Unfold the action and the product of the semidirect product into components; the ring
    -- homomorphism underlying a product of ring automorphisms is their composite by definition.
    change (g.left * FormalCoordinate.map (g.right : R →+* R) h.left) •
        F.map ((g.right : R →+* R).comp (h.right : R →+* R)) =
      g.left • (h.left • F.map (h.right : R →+* R)).map (g.right : R →+* R)
    rw [FormalGroup.map_smul, FormalGroup.map_comp, mul_smul]

/-- The action of a semilinear coordinate change `(φ, σ)` on `F` is `φ • F.map σ`. -/
theorem SemilinearFormalCoordinate.smul_def (g : SemilinearFormalCoordinate R)
    (F : FormalGroup R) : g • F = g.left • F.map (g.right : R →+* R) :=
  (rfl)

end TauCeti

namespace FormalGroup

open TauCeti

variable {R : Type*} [CommRing R]

/-- The group of semilinear automorphisms of a formal group law `F` over `R`: the pairs `(φ, σ)` of
a formal coordinate `φ` and a ring automorphism `σ` of `R` with `φ • F.map σ = F`, so that `φ` is
an isomorphism of formal group laws `σ^* F ≅ F` (`FormalGroup.semilinearAutGroupEquivSigma`). Over
a perfect field of characteristic `p` and for `F` of finite height this is the extended Morava
stabilizer group `𝔾(R, F)`. -/
abbrev semilinearAutGroup (F : FormalGroup R) : Subgroup (SemilinearFormalCoordinate R) :=
  MulAction.stabilizer (SemilinearFormalCoordinate R) F

/-- `(φ, σ)` is a semilinear automorphism of `F` exactly when `φ • F.map σ = F`. -/
theorem mem_semilinearAutGroup_iff {F : FormalGroup R} {g : SemilinearFormalCoordinate R} :
    g ∈ F.semilinearAutGroup ↔ g.left • F.map (g.right : R →+* R) = F :=
  MulAction.mem_stabilizer_iff

/-- **Semilinear automorphisms are pairs of a ring automorphism and a formal group isomorphism.**
The semilinear automorphisms `(φ, σ)` of `F` correspond to the pairs of a ring automorphism `σ`
of `R` and an isomorphism of formal group laws `σ^* F ≅ F`, by sending `(φ, σ)` to `σ` and the
isomorphism with forward series `φ`. -/
def semilinearAutGroupEquivSigma (F : FormalGroup R) :
    F.semilinearAutGroup ≃ Σ σ : RingAut R, FormalGroupIso (F.map (σ : R →+* R)) F where
  toFun g := ⟨g.val.right, (smulIso g.val.left _).trans (FormalGroupIso.ofEq
    (mem_semilinearAutGroup_iff.mp g.property))⟩
  invFun e := ⟨⟨e.snd.toFormalCoordinate, e.fst⟩,
    mem_semilinearAutGroup_iff.mpr e.snd.toFormalCoordinate_smul⟩
  left_inv g := Subtype.ext <| SemidirectProduct.ext (FormalCoordinate.ext (by simp)) rfl
  right_inv e := Sigma.ext rfl <| heq_of_eq <| FormalGroupIso.ext <| FormalGroupHom.ext <| by
    simp [PowerSeries.subst_X e.snd.toHom.hasSubst]

@[simp]
theorem semilinearAutGroupEquivSigma_apply_fst (F : FormalGroup R) (g : F.semilinearAutGroup) :
    (F.semilinearAutGroupEquivSigma g).fst = g.val.right :=
  (rfl)

@[simp]
theorem semilinearAutGroupEquivSigma_apply_snd_toHom_toPowerSeries (F : FormalGroup R)
    (g : F.semilinearAutGroup) :
    (F.semilinearAutGroupEquivSigma g).snd.toHom.toPowerSeries = g.val.left.toPowerSeries := by
  simp [semilinearAutGroupEquivSigma, PowerSeries.subst_X g.val.left.hasSubst]

end FormalGroup
