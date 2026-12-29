/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.CoordinateChange.Basic
public import TauCeti.RingTheory.PowerSeries.Coordinate.RingAut
import TauCeti.Algebra.Ring.Aut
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

* The action of the group `TauCeti.SemilinearFormalCoordinate R = FormalCoordinate R ⋊ RingAut R`
  of semilinear coordinate changes (from `TauCeti.RingTheory.PowerSeries.Coordinate.RingAut`) on
  `FormalGroup R`, by `(φ, σ) • F = φ • F.map σ`.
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

/-- Semilinear coordinate changes act on formal group laws: `(φ, σ)` first applies `σ` to the
coefficients and then changes the coordinate by `φ`. -/
instance : SMul (SemilinearFormalCoordinate R) (FormalGroup R) where
  smul g F := g.left • F.map (g.right : R →+* R)

/-- The action of a semilinear coordinate change `(φ, σ)` on `F` is `φ • F.map σ`. -/
theorem SemilinearFormalCoordinate.smul_def (g : SemilinearFormalCoordinate R)
    (F : FormalGroup R) : g • F = g.left • F.map (g.right : R →+* R) :=
  (rfl)

/-- The action of semilinear coordinate changes on formal group laws is a group action. -/
instance : MulAction (SemilinearFormalCoordinate R) (FormalGroup R) where
  one_smul F := by
    rw [SemilinearFormalCoordinate.smul_def, SemidirectProduct.one_left,
      SemidirectProduct.one_right, RingAut.toRingHom_one, FormalGroup.map_id, one_smul]
  mul_smul g h F := by
    rw [SemilinearFormalCoordinate.smul_def, SemilinearFormalCoordinate.smul_def,
      SemilinearFormalCoordinate.smul_def, SemidirectProduct.mul_left,
      SemidirectProduct.mul_right, FormalCoordinate.mapRingAut_apply, RingAut.toRingHom_mul,
      FormalGroup.map_smul, FormalGroup.map_comp, mul_smul]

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

/-- The semilinear automorphism built from a pair `(σ, f : σ^* F ≅ F)` has the forward series of
`f` as its coordinate change. -/
@[simp]
theorem semilinearAutGroupEquivSigma_symm_apply_left (F : FormalGroup R)
    (e : Σ σ : RingAut R, FormalGroupIso (F.map (σ : R →+* R)) F) :
    (F.semilinearAutGroupEquivSigma.symm e).val.left = e.snd.toFormalCoordinate :=
  (rfl)

/-- The semilinear automorphism built from a pair `(σ, f : σ^* F ≅ F)` has `σ` as its ring
automorphism. -/
@[simp]
theorem semilinearAutGroupEquivSigma_symm_apply_right (F : FormalGroup R)
    (e : Σ σ : RingAut R, FormalGroupIso (F.map (σ : R →+* R)) F) :
    (F.semilinearAutGroupEquivSigma.symm e).val.right = e.fst :=
  (rfl)

end FormalGroup
