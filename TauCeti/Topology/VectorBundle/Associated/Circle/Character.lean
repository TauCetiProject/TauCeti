/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Circle.Action
public import TauCeti.Topology.VectorBundle.Associated.Circle.FirstChernClass
public import TauCeti.Topology.VectorBundle.Associated.Extension
public import TauCeti.Topology.VectorBundle.Associated.Metric
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
import TauCeti.Topology.VectorBundle.Associated.Pullback
import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv

/-!
# The first Chern classes of the lines of characters

Let `P → B` be a principal `G`-bundle for a topological group `G`, and let `χ : G → U(1)` be a
continuous character. The group `G` acts on `ℂ` through `χ`, by `g • w = χ(g) w`; this is the
action `ContinuousMonoidHom.distribMulActionComplex χ`, explicit data rather than an instance, and
the associated bundle

`P ×_χ ℂ = TauCeti.CharacterLineBundle P χ`

is a complex line bundle over `B`. Its first Chern class is
`TauCeti.PrincipalBundle.characterFirstChernClass P χ ∈ H²(B; ℤ)`. For instance, when `G` is a torus
and `P` is a finite stage `ETₙ → BTₙ` of the universal torus bundle, `P ×_χ ℂ` is the line over
`BTₙ` given by `χ`, the Borel construction of the weight line `ℂ_χ` over a point. Whether its
Euler class is `+` or `-` the corresponding sum of coordinate classes depends on the convention
for the action of the torus on `ETₙ`; nothing in this file depends on that convention. For the
finite models `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι` of Tau Ceti these classes are computed in
`TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Character`.

The line of a character is also a real inner product plane, with the inner product of `ℂ`, on
which `G` acts by isometries (`ContinuousMonoidHom.isIsometricSMul_distribMulActionComplex`) and
multiplication by `i` is skew-adjoint: the data of a Hermitian line.
A principal frame identifies each fibre of `P ×_χ ℂ` with `ℂ`, so the fibre has an orthonormal
basis `(e, i e)` positive for the orientation underlying the complex structure
(`TauCeti.AssociatedBundle.exists_orthonormalBasis_orientation_eq_complex_characterLineBundle`).

This file shows that the first Chern class of the line of a character is additive in the
character:

`c₁(P ×_{χ ψ} ℂ) = c₁(P ×_χ ℂ) + c₁(P ×_ψ ℂ)`

(`TauCeti.PrincipalBundle.characterFirstChernClass_mul`). So `χ ↦ c₁(P ×_χ ℂ)` is a homomorphism
from the character group `G →ₜ* U(1)`, written additively, to `H²(B; ℤ)`
(`TauCeti.PrincipalBundle.characterFirstChernClassHom`). In particular the trivial character has
a line of first Chern class zero, the inverse character has the negative class, and the `k`-th
power of a character has `k` times its class
(`TauCeti.PrincipalBundle.characterFirstChernClass_zpow`).

**The proof.** The line `P ×_χ ℂ` is the line `(P ×_χ U(1)) ×_{U(1)} ℂ` of the principal
`U(1)`-bundle obtained by extending the structure group along `χ`
(`TauCeti.PrincipalBundle.characterFirstChernClass_eq_extend`). The extension `P ×_{χ ψ} U(1)` is
the tensor product `(P ×_χ U(1)) ⊗ (P ×_ψ U(1))`
(`TauCeti.PrincipalBundle.Extend.mulPrincipalEquivTensor`). The first
Chern class of a tensor product of circle bundles is the sum of their classes
(`TauCeti.PrincipalBundle.lineFirstChernClass_tensor`). Equivalent principal `U(1)`-bundles have
isomorphic lines, hence equal first Chern classes
(`TauCeti.PrincipalBundle.Equiv.lineFirstChernClass_eq`).

For a principal `U(1)`-bundle `P`, the identity character gives back the line of `P`
(`TauCeti.PrincipalBundle.characterFirstChernClass_id`), so the line of weight `k`, the character
`z ↦ zᵏ`, has first Chern class `k c₁(P ×_{U(1)} ℂ)`
(`TauCeti.PrincipalBundle.characterFirstChernClass_id_zpow`).

**Naturality.** The class of the line of a character is natural under pullback,
`c₁(f^* P ×_χ ℂ) = f^* c₁(P ×_χ ℂ)` (`TauCeti.PrincipalBundle.characterFirstChernClass_pullback`).
For the identity character of a principal `U(1)`-bundle `Q` this is the naturality of the first
Chern class of its line, `c₁(f^* Q) = f^* c₁(Q)`
(`TauCeti.PrincipalBundle.lineFirstChernClass_pullback`).
More generally, let `φ : P → Q` be a continuous map to a principal `H`-bundle covering `f`, with
`φ (p · g) = φ p · θ g`. If `ψ (θ g) = χ g` for characters `χ` of `G` and `ψ` of `H`, then
`f^* c₁(Q ×_ψ ℂ) = c₁(P ×_χ ℂ)`
(`TauCeti.PrincipalBundle.singularCohomologyMap_characterFirstChernClass_of_equivariant`).
In particular, when `Q` has the same base as `P` and `θ = ρ` is a continuous homomorphism, the
line of `ψ ∘ ρ` on `P` and the line of `ψ` on `Q` have the same class
(`TauCeti.PrincipalBundle.characterFirstChernClass_comp_of_equivariant`). When `Q` is a principal
`U(1)`-bundle, the line of `ρ` on `P` has the class of the line `Q ×_{U(1)} ℂ`
(`TauCeti.PrincipalBundle.characterFirstChernClass_eq_of_equivariant`).
For a map `φ : P → Q` covering `f` as above, but with `ψ (θ g) = (χ g)⁻¹` instead, the class
changes sign, `f^* c₁(Q ×_ψ ℂ) = -c₁(P ×_χ ℂ)`
(`TauCeti.PrincipalBundle.singularCohomologyMap_characterFirstChernClass_eq_neg`).

## Main definitions

* `ContinuousMonoidHom.distribMulActionComplex χ`: the action of `G` on `ℂ` through the character
  `χ`. It is not an instance.
* `TauCeti.CharacterLineBundle P χ`: the line bundle `P ×_χ ℂ`.
* `TauCeti.CharacterLineBundle.mkContinuousLinearEquiv χ p`: the identification `w ↦ [p, w]` of `ℂ`
  with the fibre of `p`.
* `TauCeti.PrincipalBundle.characterFirstChernClass P χ`: the first Chern class of `P ×_χ ℂ`.
* `TauCeti.PrincipalBundle.characterFirstChernClassHom P`: the homomorphism
  `χ ↦ c₁(P ×_χ ℂ)` from the additive character group.

## Main results

* `TauCeti.CharacterLineBundle.coordChange_trivializationAt`: the coordinate changes of `P ×_χ ℂ`
  are multiplication by `χ` of those of `P`.
* `TauCeti.AssociatedBundle.exists_orthonormalBasis_orientation_eq_complex_characterLineBundle`: the
  orientation of `P ×_χ ℂ` underlying its complex structure has orthonormal frames `(e, i e)`.
* `TauCeti.PrincipalBundle.characterFirstChernClass_eq_extend`: the line of `χ` is the line of the
  extension of `P` along `χ`.
* `TauCeti.PrincipalBundle.characterFirstChernClass_mul`: `c₁` is additive in the character.
* `TauCeti.PrincipalBundle.characterFirstChernClass_zpow`: the line of `χ ^ k` has first Chern
  class `k c₁(P ×_χ ℂ)`.
* `TauCeti.PrincipalBundle.characterFirstChernClass_prod`: the first Chern class of the line of a
  product of finitely many characters is the sum of the classes of their lines.
* `TauCeti.PrincipalBundle.characterFirstChernClass_id_zpow`: the line of weight `k` of a principal
  `U(1)`-bundle has `k` times the first Chern class of its line.
* `TauCeti.PrincipalBundle.characterFirstChernClass_pullback`: the class of the line of a character
  is natural under pullback.
* `TauCeti.PrincipalBundle.lineFirstChernClass_pullback`: the first Chern class of the line of a
  principal `U(1)`-bundle is natural under pullback.
* `TauCeti.PrincipalBundle.singularCohomologyMap_characterFirstChernClass_of_equivariant`: a map of
  principal bundles covering `f` and compatible with two characters pulls the class of the line of
  one back along `f` to that of the other.
* `TauCeti.PrincipalBundle.singularCohomologyMap_characterFirstChernClass_eq_neg`: a map of
  principal bundles covering `f` that inverts the character pulls the class back to its negative.
* `TauCeti.PrincipalBundle.characterFirstChernClass_comp_of_equivariant`,
  `TauCeti.PrincipalBundle.characterFirstChernClass_eq_of_equivariant`: lines of characters along
  equivariant maps of principal bundles.
* `TauCeti.PrincipalBundle.characterFirstChernClass_extend`: the line of `ψ` on the extension
  `P ×_ρ H` has the class of the line of `ψ ∘ ρ` on `P`.
* `TauCeti.PrincipalBundle.characterFirstChernClass_eq_singularCohomologyMap_of_equivariant`: an
  equivariant map of principal bundles covering `f` pulls the class of the line of a character back
  along `f`.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 17, §3 (the first Chern class of line bundles and tensor products).
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §2 (equivariant Euler classes of weight lines).
-/

public section

noncomputable section

open Bundle Module MulOpposite

namespace TauCeti

section CharacterLineBundle

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [TopologicalSpace B]
  (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] (χ : G →ₜ* Circle)

/-- The **line bundle of a character**: for a principal `G`-bundle `P → B` and a continuous
character `χ : G →ₜ* U(1)`, the complex line bundle `P ×_χ ℂ` associated to `P` by the action
`g • w = χ(g) w` of `G` on `ℂ`. The character is an explicit argument, so the action is that of `χ`
for every group `G`, the circle included. -/
abbrev CharacterLineBundle : B → Type :=
  letI := χ.distribMulActionComplex
  AssociatedBundle G P ℂ

namespace CharacterLineBundle

-- The instances of associated bundles look for an action of `G` on `ℂ` by instance search. These
-- take it from the character instead.
instance instNormedAddCommGroup (b : B) : NormedAddCommGroup (CharacterLineBundle P χ b) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.instNormedAddCommGroup b

instance instAddCommGroup (b : B) : AddCommGroup (CharacterLineBundle P χ b) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.instAddCommGroup b

instance instIsTopologicalAddGroup (b : B) : IsTopologicalAddGroup (CharacterLineBundle P χ b) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.instIsTopologicalAddGroup b

instance instModuleComplex (b : B) : Module ℂ (CharacterLineBundle P χ b) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.instModule b

instance instModuleReal (b : B) : Module ℝ (CharacterLineBundle P χ b) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.instModule b

instance instIsScalarTower (b : B) : IsScalarTower ℝ ℂ (CharacterLineBundle P χ b) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.instIsScalarTower b

instance instContinuousSMulComplex (b : B) : ContinuousSMul ℂ (CharacterLineBundle P χ b) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.instContinuousSMul b

instance instContinuousSMulReal (b : B) : ContinuousSMul ℝ (CharacterLineBundle P χ b) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.instContinuousSMul b

/-- The fibres of `P ×_χ ℂ` have the real inner product of `ℂ`. -/
instance instInnerProductSpaceReal (b : B) : InnerProductSpace ℝ (CharacterLineBundle P χ b) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.instInnerProductSpace b

instance instVectorBundleComplex : VectorBundle ℂ ℂ (CharacterLineBundle P χ) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.instVectorBundle

instance instVectorBundleReal : VectorBundle ℝ ℂ (CharacterLineBundle P χ) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.instVectorBundle

variable {P}

/-- The class `[p, w]` in `P ×_χ ℂ` of a point `p` of `P` and `w : ℂ`. -/
abbrev mk {b : B} (p : P b) (w : ℂ) : CharacterLineBundle P χ b :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.mk G p w

/-- `[p · g, w] = [p, χ(g) w]` in the line bundle of `χ`. -/
theorem mk_op_smul {b : B} (p : P b) (g : G) (w : ℂ) :
    mk χ (op g • p) w = mk χ p (χ g * w) :=
  letI := χ.distribMulActionComplex
  (AssociatedBundle.mk_smul p g w).trans (congrArg (mk χ p) (χ.distribMulActionComplex_smul g w))

/-- The class `[p, 0]` is the zero of the fibre. -/
theorem mk_zero {b : B} (p : P b) : mk χ p 0 = 0 :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.mk_zero p

/-- The classes `[p, w]` for a fixed point `p` are additive in `w`. -/
theorem mk_add {b : B} (p : P b) (v w : ℂ) : mk χ p (v + w) = mk χ p v + mk χ p w :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.mk_add p v w

/-- The classes `[p, w]` for a fixed point `p` respect negation. -/
theorem mk_neg {b : B} (p : P b) (w : ℂ) : mk χ p (-w) = -mk χ p w :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.mk_neg p w

/-- The classes `[p, w]` for a fixed point `p` are `ℂ`-linear in `w`. -/
theorem mk_smul_scalar {b : B} (p : P b) (r w : ℂ) : mk χ p (r • w) = r • mk χ p w :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.mk_smul_scalar p r w

/-- `[p, v] = [q, w]` exactly when `v = χ(g) w`, where `g` is the element of `G` dividing `p` and
`q`. -/
theorem mk_eq_mk_iff {b : B} {p q : P b} {v w : ℂ} :
    mk χ p v = mk χ q w ↔ v = χ (PrincipalBundle.division G p q) * w :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.mk_eq_mk_iff.trans
    (Eq.congr_right (χ.distribMulActionComplex_smul (PrincipalBundle.division G p q) w))

/-- The class `[p, w]` has the norm of `w`. -/
theorem norm_mk {b : B} (p : P b) (w : ℂ) : ‖mk χ p w‖ = ‖w‖ :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.norm_mk p w

/-- The real inner product of two classes in the same frame `p` is that of `ℂ`. -/
theorem inner_mk {b : B} (p : P b) (v w : ℂ) : inner ℝ (mk χ p v) (mk χ p w) = inner ℝ v w :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.inner_mk p v w

/-- Each point `p` of the fibre of `P` identifies `ℂ` with the fibre of `P ×_χ ℂ`. -/
theorem mk_bijective {b : B} (p : P b) : Function.Bijective (mk χ p) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.mk_bijective p

/-- The continuous linear equivalence `w ↦ [p, w]` from `ℂ` to the fibre of `P ×_χ ℂ` at a point
`p` of `P`, for the action `χ.distribMulActionComplex` of `G` on `ℂ`. -/
def mkContinuousLinearEquiv {b : B} (p : P b) : ℂ ≃L[ℂ] CharacterLineBundle P χ b :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.mkContinuousLinearEquiv ℂ G p

/-- The identification of `ℂ` with the fibre at `p` sends `w` to the class `[p, w]`. -/
@[simp]
theorem mkContinuousLinearEquiv_apply {b : B} (p : P b) (w : ℂ) :
    mkContinuousLinearEquiv χ p w = mk χ p w :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.mkContinuousLinearEquiv_apply p w

/-- The coordinate of the class `[q, w]` with respect to the point `p` is `χ(g) w`, where `g` is
the element of `G` dividing `p` and `q`. -/
@[simp]
theorem mkContinuousLinearEquiv_symm_apply_mk {b : B} (p q : P b) (w : ℂ) :
    (mkContinuousLinearEquiv χ p).symm (mk χ q w) = χ (PrincipalBundle.division G p q) * w :=
  letI := χ.distribMulActionComplex
  (AssociatedBundle.mkContinuousLinearEquiv_symm_apply_mk p q w).trans
    (χ.distribMulActionComplex_smul _ w)

variable {χ}

/-- Every point of `P ×_χ ℂ` is a class `[p, w]`. -/
theorem exists_mk {b : B} (v : CharacterLineBundle P χ b) : ∃ (p : P b) (w : ℂ), mk χ p w = v :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.exists_mk v

/-- The coordinate changes of `P ×_χ ℂ` are multiplication by `χ` of those of `P`. -/
theorem coordChange_trivializationAt {b b' x : B} (hb : x ∈ (trivializationAt G P b).baseSet)
    (hb' : x ∈ (trivializationAt G P b').baseSet) (w : ℂ) :
    (trivializationAt ℂ (CharacterLineBundle P χ) b).coordChange
        (trivializationAt ℂ (CharacterLineBundle P χ) b') x w =
      χ ((trivializationAt G P b).coordChange (trivializationAt G P b') x 1) * w :=
  letI := χ.distribMulActionComplex
  (AssociatedBundle.coordChange_trivializationAt hb hb' w).trans
    (χ.distribMulActionComplex_smul _ w)

/-- In the preferred trivialization at `b'`, the class `[p, w]` has coordinate `χ(g) w`, where `g`
is the coordinate of `p` in the preferred trivialization of `P` at `b'`. -/
theorem trivializationAt_mk_snd {b' b : B} (hb : b ∈ (trivializationAt G P b').baseSet) (p : P b)
    (w : ℂ) :
    (trivializationAt ℂ (CharacterLineBundle P χ) b' ⟨b, mk χ p w⟩).2 =
      χ (trivializationAt G P b' ⟨b, p⟩).2 * w :=
  letI := χ.distribMulActionComplex
  (AssociatedBundle.trivializationAt_mk_snd hb p w).trans (χ.distribMulActionComplex_smul _ w)

/-- The class `[p, w]` vanishes exactly when `w` does. -/
theorem mk_eq_zero_iff {b : B} (p : P b) (w : ℂ) : mk χ p w = 0 ↔ w = 0 :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.mk_eq_zero_iff p w

end CharacterLineBundle

end CharacterLineBundle

namespace AssociatedBundle

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [TopologicalSpace B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] {χ : G →ₜ* Circle}

/-- **The complex orientation of the line of a character has the frames `(e, i e)`.** Every fibre of
`P ×_χ ℂ` has an orthonormal basis `(e, i e)` which is positive for the orientation underlying the
complex structure. -/
theorem exists_orthonormalBasis_orientation_eq_complex_characterLineBundle
    (h : 2 * finrank ℂ ℂ = 2) (x : B) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ (CharacterLineBundle P χ x),
      b.toBasis.orientation = VectorBundleOrientation.reindex (finCongr h)
          (VectorBundleOrientation.complex ℂ (CharacterLineBundle P χ)) x ∧
        b 1 = Complex.I • b 0 := by
  let _ := χ.distribMulActionComplex
  have := VectorBundle.finiteDimensional ℂ ℂ (CharacterLineBundle P χ) x
  obtain ⟨p⟩ := nonempty_fiber_of_nonempty G P x
  -- A principal frame `p` identifies the fibre with `ℂ`, complex linearly and isometrically.
  let f : ℂ ≃ₗ[ℂ] CharacterLineBundle P χ x := (mkContinuousLinearEquiv ℂ G p).toLinearEquiv
  let e : ℂ ≃ₗᵢ[ℝ] CharacterLineBundle P χ x := mkLinearIsometryEquiv ℝ G p
  refine ⟨Complex.orthonormalBasisOneI.map e, ?_, ?_⟩
  · have hb : (Complex.orthonormalBasisOneI.map e).toBasis =
        Complex.basisOneI.map (f.restrictScalars ℝ) := by
      ext i
      simp [e, f]
    rw [hb, Basis.orientation_map, ← Complex.orientation,
      VectorBundleOrientation.reindex_apply, VectorBundleOrientation.complex_apply,
      Orientation.reindex_finCongr_reindex_finCongr, ← reindex_complexOrientation_complex,
      Orientation.map_reindex, f.map_complexOrientation,
      Orientation.reindex_finCongr_reindex_finCongr]
  · have h1 : f Complex.I = Complex.I • f 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    simpa [e, f] using h1

end AssociatedBundle

variable {G : Type} [Group G] [TopologicalSpace G]

namespace PrincipalBundle

variable {B : Type} [TopologicalSpace B]

variable (P : B → Type) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

/-- The **first Chern class of the line of a character**: for a principal `G`-bundle `P → B` and a
continuous character `χ : G →ₜ* U(1)`, the class `c₁(P ×_χ ℂ) ∈ H²(B; ℤ)` of the complex line
bundle associated to `P` by the action of `G` on `ℂ` through `χ`. -/
def characterFirstChernClass (χ : G →ₜ* Circle) :
    (TopCat.of B).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  lineFirstChernClass ℂ (CharacterLineBundle P χ) (finrank_self ℂ)

/-- The first Chern class of the line of a character is that of the associated line bundle. -/
theorem characterFirstChernClass_def (χ : G →ₜ* Circle) :
    characterFirstChernClass P χ =
      lineFirstChernClass ℂ (CharacterLineBundle P χ) (finrank_self ℂ) :=
  (rfl)

/-- **The line of a character is the line of the extension along it**: `P ×_χ ℂ` is isomorphic to
the line `(P ×_χ U(1)) ×_{U(1)} ℂ`, by `[p, w] ↦ [[p, 1], w]`, so the two have the same first
Chern class. -/
theorem characterFirstChernClass_eq_extend (χ : G →ₜ* Circle) :
    characterFirstChernClass P χ =
      lineFirstChernClass ℂ
        (AssociatedBundle Circle (Extend P (χ : G →* Circle) (map_continuous χ)) ℂ)
        (finrank_self ℂ) := by
  rw [characterFirstChernClass_def, lineFirstChernClass_def, lineFirstChernClass_def]
  let _ := χ.distribMulActionComplex
  exact complexEulerClass_eq_of_fiberwise (finrank_self ℂ) (finrank_self ℂ)
    (Extend.continuous_associatedEquivOfEquivariant (P := P) (χ : G →* Circle) (map_continuous χ)
      (ContinuousLinearEquiv.refl ℂ ℂ) χ.distribMulActionComplex_smul_eq_circle_smul)

/-- **The first Chern class of the line of a character is additive in the character**:
`c₁(P ×_{χ ψ} ℂ) = c₁(P ×_χ ℂ) + c₁(P ×_ψ ℂ)`. -/
@[simp]
theorem characterFirstChernClass_mul (χ ψ : G →ₜ* Circle) :
    characterFirstChernClass P (χ * ψ) =
      characterFirstChernClass P χ + characterFirstChernClass P ψ := by
  rw [characterFirstChernClass_eq_extend, characterFirstChernClass_eq_extend,
    characterFirstChernClass_eq_extend, ← lineFirstChernClass_tensor]
  exact (Extend.mulPrincipalEquivTensor P χ ψ).lineFirstChernClass_eq

/-- **The trivial character has a line of first Chern class zero.** -/
@[simp]
theorem characterFirstChernClass_one : characterFirstChernClass P (1 : G →ₜ* Circle) = 0 := by
  have h := characterFirstChernClass_mul P (1 : G →ₜ* Circle) 1
  rw [mul_one] at h
  exact left_eq_add.1 h

/-- The **first Chern class of the line of a character**, as a homomorphism
`χ ↦ c₁(P ×_χ ℂ)` from the group of continuous characters `G →ₜ* U(1)`, written additively, to
`H²(B; ℤ)`. -/
def characterFirstChernClassHom :
    Additive (G →ₜ* Circle) →+
      (TopCat.of B).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 where
  toFun χ := characterFirstChernClass P χ.toMul
  map_zero' := characterFirstChernClass_one P
  map_add' χ ψ := characterFirstChernClass_mul P χ.toMul ψ.toMul

@[simp]
theorem characterFirstChernClassHom_apply (χ : Additive (G →ₜ* Circle)) :
    characterFirstChernClassHom P χ = characterFirstChernClass P χ.toMul :=
  (rfl)

/-- The inverse character has a line of the negative first Chern class. -/
@[simp]
theorem characterFirstChernClass_inv (χ : G →ₜ* Circle) :
    characterFirstChernClass P χ⁻¹ = -characterFirstChernClass P χ :=
  map_neg (characterFirstChernClassHom P) (Additive.ofMul χ)

/-- The `k`-th power of a character has a line of `k` times its first Chern class. -/
@[simp]
theorem characterFirstChernClass_zpow (χ : G →ₜ* Circle) (k : ℤ) :
    characterFirstChernClass P (χ ^ k) = k • characterFirstChernClass P χ :=
  map_zsmul (characterFirstChernClassHom P) k (Additive.ofMul χ)

/-- The `n`-th power of a character has a line of `n` times its first Chern class. -/
@[simp]
theorem characterFirstChernClass_pow (χ : G →ₜ* Circle) (n : ℕ) :
    characterFirstChernClass P (χ ^ n) = n • characterFirstChernClass P χ :=
  map_nsmul (characterFirstChernClassHom P) n (Additive.ofMul χ)

/-- The product of a finite family of characters has a line of the sum of their first Chern
classes. -/
@[simp]
theorem characterFirstChernClass_prod {ι : Type*} (s : Finset ι) (χ : ι → G →ₜ* Circle) :
    characterFirstChernClass P (∏ i ∈ s, χ i) = ∑ i ∈ s, characterFirstChernClass P (χ i) :=
  map_prod (characterFirstChernClassHom P).toMultiplicative χ s

/-- The quotient of two characters has a line of the difference of their first Chern classes. -/
@[simp]
theorem characterFirstChernClass_div (χ ψ : G →ₜ* Circle) :
    characterFirstChernClass P (χ / ψ) =
      characterFirstChernClass P χ - characterFirstChernClass P ψ :=
  map_sub (characterFirstChernClassHom P) (Additive.ofMul χ) (Additive.ofMul ψ)

section Circle

variable (Q : B → Type) [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Circle Q] [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q]

/-- **The identity character of a principal `U(1)`-bundle gives back its line**: the line of the
identity character of `U(1)` has the first Chern class of `Q ×_{U(1)} ℂ`. -/
@[simp]
theorem characterFirstChernClass_id :
    characterFirstChernClass Q (ContinuousMonoidHom.id Circle) =
      lineFirstChernClass ℂ (AssociatedBundle Circle Q ℂ) (finrank_self ℂ) := by
  rw [characterFirstChernClass_eq_extend]
  exact (Extend.principalEquivOfEquivariant (P := Q)
    ((ContinuousMonoidHom.id Circle : Circle →ₜ* Circle) : Circle →* Circle)
    (map_continuous (ContinuousMonoidHom.id Circle)) (fun _ q ↦ q)
    (fun _ _ _ ↦ by rw [MonoidHom.coe_ofClass, ContinuousMonoidHom.coe_id, id_eq])
    (continuous_id.congr fun _ ↦ rfl)).lineFirstChernClass_eq

/-- **The line of weight `k` of a principal `U(1)`-bundle**, associated by the character
`z ↦ zᵏ`, has `k` times the first Chern class of the line `Q ×_{U(1)} ℂ`. -/
theorem characterFirstChernClass_id_zpow (k : ℤ) :
    characterFirstChernClass Q (ContinuousMonoidHom.id Circle ^ k) =
      k • lineFirstChernClass ℂ (AssociatedBundle Circle Q ℂ) (finrank_self ℂ) := by
  rw [characterFirstChernClass_zpow, characterFirstChernClass_id]

-- At the concrete group `Circle`, the line bundle of a character still uses the character, and not
-- the action of `Circle` on `ℂ` by multiplication.
example (k : ℤ) :
    lineFirstChernClass ℂ (CharacterLineBundle Q (ContinuousMonoidHom.id Circle ^ k))
        (finrank_self ℂ) =
      k • lineFirstChernClass ℂ (AssociatedBundle Circle Q ℂ) (finrank_self ℂ) :=
  characterFirstChernClass_id_zpow Q k

end Circle

section Naturality

/-- **The line of a character along an equivariant map to a circle bundle.** If `φ : P → Q` is a
continuous fibrewise map to a principal `U(1)`-bundle `Q` with `φ (p · g) = φ p · ρ g` for a
continuous character `ρ` of `G`, then the line of `ρ` on `P` has the first Chern class of the line
`Q ×_{U(1)} ℂ`. -/
theorem characterFirstChernClass_eq_of_equivariant (Q : B → Type)
    [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle Circle Q]
    [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q] (ρ : G →ₜ* Circle)
    (φ : ∀ b, P b → Q b) (hφ : ∀ b (p : P b) (g : G), φ b (op g • p) = op (ρ g) • φ b p)
    (hφc : Continuous fun x : TotalSpace G P ↦ TotalSpace.mk' Circle x.proj (φ x.proj x.snd)) :
    characterFirstChernClass P ρ =
      lineFirstChernClass ℂ (AssociatedBundle Circle Q ℂ) (finrank_self ℂ) := by
  rw [characterFirstChernClass_eq_extend]
  exact (Extend.principalEquivOfEquivariant (ρ : G →* Circle) (map_continuous ρ) φ hφ
    hφc).lineFirstChernClass_eq

/-- **Naturality of the line of a character**: for a continuous map `f : B' → B`, the line of `χ`
on the pullback `f^* P` has first Chern class `f^* c₁(P ×_χ ℂ)`. -/
theorem characterFirstChernClass_pullback [∀ b, Nonempty (P b)] {B' : Type} [TopologicalSpace B']
    (f : C(B', B)) (χ : G →ₜ* Circle) :
    characterFirstChernClass ((f : B' → B) *ᵖ P) χ =
      TopCat.singularCohomologyMap (TopCat.ofHom f) 2 (characterFirstChernClass P χ) := by
  rw [characterFirstChernClass_def, characterFirstChernClass_def, lineFirstChernClass_def,
    lineFirstChernClass_def]
  let _ := χ.distribMulActionComplex
  refine complexEulerClass_eq_singularCohomologyMap_of_fiberwise (F := ℂ)
    (E := CharacterLineBundle P χ) (F' := ℂ)
    (E' := CharacterLineBundle ((f : B' → B) *ᵖ P) χ) (g := f) (finrank_self ℂ) (finrank_self ℂ)
    (φ := fun y ↦ AssociatedBundle.pullbackContinuousLinearEquiv ℂ f y) ?_
  have h := (Pullback.continuous_lift ℂ (CharacterLineBundle P χ) f).comp
    (AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := ℂ) f).continuous
  refine h.congr fun v ↦ ?_
  rw [Function.comp_apply, AssociatedBundle.pullbackHomeomorph_apply]
  exact (Pullback.lift_mk (F := ℂ) _ _ _).trans (congrArg (TotalSpace.mk _)
    (AssociatedBundle.pullbackContinuousLinearEquiv_apply f v.proj v.snd).symm)

/-- **Naturality of the first Chern class of a circle bundle**: for a continuous map `f : B' → B`
and a principal `U(1)`-bundle `Q` over `B`, the line of the pullback `f *ᵖ Q` has first Chern class
`c₁(f^* Q) = f^* c₁(Q)`. The fibre bundle structure of `f *ᵖ Q` uses the nonemptiness of the
fibres of `Q`, derived from the structure group (`TauCeti.nonempty_fiber_of_nonempty`). -/
theorem lineFirstChernClass_pullback (Q : B → Type) [TopologicalSpace (TotalSpace Circle Q)]
    [∀ b, TopologicalSpace (Q b)] [FiberBundle Circle Q] [∀ b, MulAction Circleᵐᵒᵖ (Q b)]
    [PrincipalBundle Circle Q] {B' : Type} [TopologicalSpace B'] (f : C(B', B)) :
    letI (b : B) := nonempty_fiber_of_nonempty Circle Q b
    lineFirstChernClass ℂ (AssociatedBundle Circle ((f : B' → B) *ᵖ Q) ℂ) (finrank_self ℂ) =
      TopCat.singularCohomologyMap (TopCat.ofHom f) 2
        (lineFirstChernClass ℂ (AssociatedBundle Circle Q ℂ) (finrank_self ℂ)) := by
  let (b : B) := nonempty_fiber_of_nonempty Circle Q b
  rw [← characterFirstChernClass_id, ← characterFirstChernClass_id,
    characterFirstChernClass_pullback]

/-- **The line of a character along a map of principal bundles.** Let `P → B` be a principal
`G`-bundle, `Q → B'` a principal `H`-bundle, and `φ : P → Q` a continuous map covering
`f : B → B'` with `φ (p · g) = φ p · θ g`. If characters `χ` of `G` and `ψ` of `H` satisfy
`ψ (θ g) = χ g`, then `f^* c₁(Q ×_ψ ℂ) = c₁(P ×_χ ℂ)`. Neither continuity of `θ : G → H` nor
`θ (g g') = θ g · θ g'` is a hypothesis, and the proof uses neither: `φ` induces an equivariant map
from `P` to the pullback of `Q ×_ψ U(1)`. When `B` is nonempty, the second follows from the
equivariance of `φ`, because `H` acts freely on the fibres of `Q`. -/
theorem singularCohomologyMap_characterFirstChernClass_of_equivariant {H : Type} [Group H]
    [TopologicalSpace H] {B' : Type} [TopologicalSpace B'] (Q : B' → Type)
    [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle H Q]
    [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q] {χ : G →ₜ* Circle} {ψ : H →ₜ* Circle}
    {f : C(B, B')} {φ : ∀ b, P b → Q (f b)} {θ : G → H}
    (hφ : ∀ b (p : P b) (g : G), φ b (op g • p) = op (θ g) • φ b p)
    (hθ : ∀ g, ψ (θ g) = χ g)
    (hφc : Continuous fun x : TotalSpace G P ↦ TotalSpace.mk' H (f x.proj) (φ x.proj x.snd)) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) 2 (characterFirstChernClass Q ψ) =
      characterFirstChernClass P χ := by
  let (b : B') :=
    nonempty_fiber_of_nonempty Circle (Extend Q (ψ : H →* Circle) (map_continuous ψ)) b
  rw [characterFirstChernClass_eq_extend Q, ← lineFirstChernClass_pullback]
  refine (characterFirstChernClass_eq_of_equivariant P
    ((f : B → B') *ᵖ (Extend Q (ψ : H →* Circle) (map_continuous ψ))) χ
    (fun b p ↦ Extend.inl (ψ : H →* Circle) (map_continuous ψ) (φ b p)) (fun b p g ↦ ?_)
    (Pullback.continuous_iff.2 ⟨FiberBundle.continuous_proj G P,
      (Extend.continuous_inl Q (ψ : H →* Circle) (map_continuous ψ)).comp hφc⟩)).symm
  rw [hφ, Extend.inl_smul, MonoidHom.coe_ofClass, hθ]
  -- The fibre of the pullback over `b` is the fibre over `f b`, with the same action of `U(1)`.
  rfl

/-- **The line of a character along a map of principal bundles that inverts it.** Let `P → B` be a
principal `G`-bundle, `Q → B'` a principal `H`-bundle, and `φ : P → Q` a continuous map covering
`f : B → B'` with `φ (p · g) = φ p · θ g`. If characters `χ` of `G` and `ψ` of `H` satisfy
`ψ (θ g) = (χ g)⁻¹`, then `f^* c₁(Q ×_ψ ℂ) = -c₁(P ×_χ ℂ)`. For charge conjugation in
Seiberg–Witten theory, with `χ` and `ψ` the evaluations of gauge transformations at a point and
`θ g = g⁻¹`, this says that the point class pulls back to its negative. -/
theorem singularCohomologyMap_characterFirstChernClass_eq_neg {H : Type} [Group H]
    [TopologicalSpace H] {B' : Type} [TopologicalSpace B'] (Q : B' → Type)
    [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle H Q]
    [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q] {χ : G →ₜ* Circle} {ψ : H →ₜ* Circle}
    {f : C(B, B')} {φ : ∀ b, P b → Q (f b)} {θ : G → H}
    (hφ : ∀ b (p : P b) (g : G), φ b (op g • p) = op (θ g) • φ b p)
    (hθ : ∀ g, ψ (θ g) = (χ g)⁻¹)
    (hφc : Continuous fun x : TotalSpace G P ↦ TotalSpace.mk' H (f x.proj) (φ x.proj x.snd)) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) 2 (characterFirstChernClass Q ψ) =
      -characterFirstChernClass P χ := by
  rw [singularCohomologyMap_characterFirstChernClass_of_equivariant P Q (χ := χ⁻¹) hφ hθ hφc,
    characterFirstChernClass_inv]

/-- **Lines of characters along an equivariant map.** Let `ρ : G → H` be a continuous homomorphism,
let `Q` be a principal `H`-bundle over the same base as `P`, and let `φ : P → Q` be a continuous
fibrewise map with `φ (p · g) = φ p · ρ g`. Then for every character `ψ` of `H`, the line of
`ψ ∘ ρ` on `P` and the line of `ψ` on `Q` have the same first Chern class,
`c₁(P ×_{ψ ∘ ρ} ℂ) = c₁(Q ×_ψ ℂ)`. -/
theorem characterFirstChernClass_comp_of_equivariant {H : Type} [Group H] [TopologicalSpace H]
    (Q : B → Type) [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q] (ρ : G →ₜ* H)
    (ψ : H →ₜ* Circle) (φ : ∀ b, P b → Q b)
    (hφ : ∀ b (p : P b) (g : G), φ b (op g • p) = op (ρ g) • φ b p)
    (hφc : Continuous fun x : TotalSpace G P ↦ TotalSpace.mk' H x.proj (φ x.proj x.snd)) :
    characterFirstChernClass P (ψ.comp ρ) = characterFirstChernClass Q ψ := by
  have h := singularCohomologyMap_characterFirstChernClass_of_equivariant P Q
    (f := ContinuousMap.id B) (χ := ψ.comp ρ) hφ (fun _ ↦ rfl) hφc
  rw [← h, TopCat.ofHom_id, TopCat.singularCohomologyMap_id, ModuleCat.id_apply]

/-- **Lines of characters of an extension.** For a continuous homomorphism `ρ : G → H` and a
character `ψ` of `H`, the line of `ψ` on the extension `P ×_ρ H` has the first Chern class of the
line of `ψ ∘ ρ` on `P`. -/
theorem characterFirstChernClass_extend {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (ρ : G →* H) (hρ : Continuous ρ) (ψ : H →ₜ* Circle) :
    characterFirstChernClass (Extend P ρ hρ) ψ = characterFirstChernClass P (ψ.comp ⟨ρ, hρ⟩) :=
  (characterFirstChernClass_comp_of_equivariant P (Extend P ρ hρ) ⟨ρ, hρ⟩ ψ
    (fun _ ↦ Extend.inl ρ hρ) (fun _ ↦ Extend.inl_smul ρ hρ) (Extend.continuous_inl P ρ hρ)).symm

/-- **The line of a character along an equivariant map covering a map of bases.** Let `P → B` and
`Q → B'` be principal `G`-bundles and `Φ` a continuous equivariant map between their total spaces
covering `f : B → B'`. Then `c₁(P ×_χ ℂ) = f^* c₁(Q ×_χ ℂ)` for every character `χ` of `G`: the map
`Φ` identifies `P` with the pullback of `Q`. -/
theorem characterFirstChernClass_eq_singularCohomologyMap_of_equivariant
    {B' : Type} [TopologicalSpace B'] (Q : B' → Type) [TopologicalSpace (TotalSpace G Q)]
    [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)]
    [PrincipalBundle G Q] (χ : G →ₜ* Circle) (f : C(B, B'))
    {Φ : TotalSpace G P → TotalSpace G Q} (hΦ : Continuous Φ)
    (hΦG : ∀ (g : G) x, Φ (op g • x) = op g • Φ x) (hΦf : ∀ x, (Φ x).proj = f x.proj) :
    characterFirstChernClass P χ =
      TopCat.singularCohomologyMap (TopCat.ofHom f) 2 (characterFirstChernClass Q χ) := by
  -- Read `Φ` as a family of maps `P b → Q (f b)` of the fibres.
  have h (b : B) (p : P b) : ∃ q : Q (f b), Φ ⟨b, p⟩ = ⟨f b, q⟩ := by
    have hb := hΦf ⟨b, p⟩
    generalize Φ ⟨b, p⟩ = y at hb ⊢
    obtain ⟨c, q⟩ := y
    obtain rfl : c = f b := hb
    exact ⟨q, rfl⟩
  choose φ hφ using h
  refine (singularCohomologyMap_characterFirstChernClass_of_equivariant P Q (θ := id)
    (fun b p g ↦ TotalSpace.mk_injective (F := G) (f b) ?_) (fun _ ↦ rfl)
    (hΦ.congr fun x ↦ hφ _ _)).symm
  exact (hφ b _).symm.trans ((hΦG g ⟨b, p⟩).trans (congrArg (op g • ·) (hφ b p)))

end Naturality

end PrincipalBundle

end TauCeti
