/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.Circle.FirstChernClass
public import TauCeti.Topology.VectorBundle.Associated.Extension
public import TauCeti.Topology.VectorBundle.Associated.Metric
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
import TauCeti.Topology.VectorBundle.Associated.Pullback
import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv
import TauCeti.Analysis.Complex.Inner

/-!
# The first Chern classes of the lines of characters

Let `P → B` be a principal `G`-bundle for a topological group `G`, and let `χ : G → U(1)` be a
continuous character. The group `G` acts on `ℂ` through `χ`, by `g • w = χ(g) w`; this is the
model `TauCeti.CharacterLine χ`, and the associated bundle

`P ×_χ ℂ = AssociatedBundle G P (CharacterLine χ)`

is a complex line bundle over `B`. Its first Chern class is
`TauCeti.PrincipalBundle.characterFirstChernClass P χ ∈ H²(B; ℤ)`. For instance, when `G` is a torus
and `P` is a finite stage `ETₙ → BTₙ` of the universal torus bundle, `P ×_χ ℂ` is the line over
`BTₙ` given by `χ`, the Borel construction of the weight line `ℂ_χ` over a point. Whether its
Euler class is `+` or `-` the corresponding sum of coordinate classes depends on the convention
for the action of the torus on `ETₙ`; nothing in this file depends on that convention. For the
finite models `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι` of Tau Ceti these classes are computed in
`TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Character`.

The line of a character is also a real inner product plane, with the inner product of `ℂ`, on
which `G` acts by isometries (`TauCeti.CharacterLine.instIsIsometricSMul`) and multiplication by
`i` is skew-adjoint (`TauCeti.CharacterLine.real_inner_I_smul_left`): the data of a Hermitian line.
A principal frame identifies each fibre of `P ×_χ ℂ` with `ℂ`, so the fibre has an orthonormal
basis `(e, i e)` positive for the orientation underlying the complex structure
(`TauCeti.AssociatedBundle.exists_orthonormalBasis_orientation_eq_complex_characterLine`).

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

* `TauCeti.CharacterLine χ`: the line `ℂ` on which `G` acts through the character `χ`.
* `TauCeti.PrincipalBundle.characterFirstChernClass P χ`: the first Chern class of `P ×_χ ℂ`.
* `TauCeti.PrincipalBundle.characterFirstChernClassHom P`: the homomorphism
  `χ ↦ c₁(P ×_χ ℂ)` from the additive character group.

## Main results

* `TauCeti.CharacterLine.real_inner_I_smul_left`: multiplication by `i` on the line of a character
  is skew-adjoint.
* `TauCeti.AssociatedBundle.exists_orthonormalBasis_orientation_eq_complex_characterLine`: the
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

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The **line of a character**: the complex line `ℂ`, on which a topological group `G` acts
through a continuous character `χ : G →ₜ* U(1)`, by `g • w = χ(g) w`
(`TauCeti.CharacterLine.toComplex_smul`).

**Warning.** When `G` is `Circle` or `ℂˣ`, instance search finds Mathlib's action
(`Circle.instSMul`, `Units.instSMul`), which is `g • w = (g : ℂ) • w` and ignores `χ`. This affects
`g • w` and `AssociatedBundle G P (CharacterLine χ)` written at these groups. Other concrete groups
with their own action on complex modules may similarly override the action through `χ`. In these
cases, write the action through `χ` as `χ g • w`, and pass
`(CharacterLine.instDistribMulAction χ).toMulAction` and
`CharacterLine.instContinuousSMul χ` to `AssociatedBundle` explicitly. Definitions and lemmas
stated for a general `G`, such as `TauCeti.PrincipalBundle.characterFirstChernClass`, use the
action through `χ` at every group. -/
def CharacterLine (_χ : G →ₜ* Circle) : Type := ℂ

namespace CharacterLine

variable (χ : G →ₜ* Circle)

instance instNormedAddCommGroup : NormedAddCommGroup (CharacterLine χ) :=
  inferInstanceAs (NormedAddCommGroup ℂ)

instance instNormedSpaceComplex : NormedSpace ℂ (CharacterLine χ) :=
  inferInstanceAs (NormedSpace ℂ ℂ)

instance instNormedSpaceReal : NormedSpace ℝ (CharacterLine χ) :=
  inferInstanceAs (NormedSpace ℝ ℂ)

instance instIsScalarTower : IsScalarTower ℝ ℂ (CharacterLine χ) :=
  inferInstanceAs (IsScalarTower ℝ ℂ ℂ)

instance instFiniteDimensional : FiniteDimensional ℂ (CharacterLine χ) :=
  inferInstanceAs (FiniteDimensional ℂ ℂ)

/-- `G` acts on the line of `χ` through `χ`. -/
instance instDistribMulAction : DistribMulAction G (CharacterLine χ) :=
  DistribMulAction.compHom (CharacterLine χ) (Circle.coeHom.comp (χ : G →* Circle))

variable {χ} in
/-- `g` acts on the line of `χ` as the scalar `χ g`. -/
theorem smul_def (g : G) (w : CharacterLine χ) : g • w = (χ g : ℂ) • w :=
  (rfl)

variable {χ} in
/-- `g` acts on the line of `χ` as the unit complex number `χ g` does. -/
theorem smul_eq_circle_smul (g : G) (w : CharacterLine χ) : g • w = χ g • w := by
  rw [smul_def, Circle.smul_def]

instance instSMulCommClass : SMulCommClass G ℂ (CharacterLine χ) where
  smul_comm g c w := by rw [smul_def, smul_def, smul_comm]

instance instContinuousSMul : ContinuousSMul G (CharacterLine χ) where
  continuous_smul := by
    simp only [smul_def]
    exact (continuous_subtypeVal.comp ((map_continuous χ).comp continuous_fst)).smul
      continuous_snd

/-- The line of `χ` as `ℂ`. -/
def toComplex : CharacterLine χ ≃L[ℂ] ℂ := ContinuousLinearEquiv.refl ℂ ℂ

variable {χ} in
/-- `g` acts on the line of `χ` by multiplication by `χ g`. -/
@[simp]
theorem toComplex_smul (g : G) (w : CharacterLine χ) :
    toComplex χ (g • w) = χ g • toComplex χ w := by
  rw [smul_def, map_smul, Circle.smul_def]

variable {χ} in
/-- The identification of the line of `χ` with `ℂ` preserves norms. -/
@[simp]
theorem norm_toComplex (w : CharacterLine χ) : ‖toComplex χ w‖ = ‖w‖ :=
  (rfl)

/-- The line of a character has complex dimension one. -/
theorem finrank_eq_one : finrank ℂ (CharacterLine χ) = 1 :=
  finrank_self ℂ

/-- The line of a character is a real plane. -/
theorem finrank_real_eq_two : finrank ℝ (CharacterLine χ) = 2 :=
  Complex.finrank_real_complex

/-- The real inner product of the line of a character is that of `ℂ`, `⟪w, w'⟫ = Re (conj w w')`. -/
instance instInnerProductSpaceReal : InnerProductSpace ℝ (CharacterLine χ) :=
  inferInstanceAs (InnerProductSpace ℝ ℂ)

variable {χ} in
/-- Multiplication by `i` on the line of a character is skew-adjoint for its real inner product. -/
theorem real_inner_I_smul_left (w w' : CharacterLine χ) :
    inner ℝ (Complex.I • w) w' = -inner ℝ w (Complex.I • w') :=
  Complex.real_inner_I_mul_left w w'

instance instSMulCommClassReal : SMulCommClass G ℝ (CharacterLine χ) where
  smul_comm g c w := by rw [smul_def, smul_def, smul_comm]

/-- `G` acts on the line of a character by isometries, through the unit circle. -/
instance instIsIsometricSMul : IsIsometricSMul G (CharacterLine χ) where
  isometry_smul g := by
    simpa only [← smul_eq_circle_smul] using isometry_smul (CharacterLine χ) (χ g)

end CharacterLine

namespace AssociatedBundle

variable {B : Type} [TopologicalSpace B] {P : B → Type} [TopologicalSpace (TotalSpace G P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {χ : G →ₜ* Circle}

/-- **The complex orientation of the line of a character has the frames `(e, i e)`.** Every fibre of
`P ×_χ ℂ` has an orthonormal basis `(e, i e)` which is positive for the orientation underlying the
complex structure. -/
theorem exists_orthonormalBasis_orientation_eq_complex_characterLine
    (h : 2 * finrank ℂ (CharacterLine χ) = 2) (x : B) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ (AssociatedBundle G P (CharacterLine χ) x),
      b.toBasis.orientation = VectorBundleOrientation.reindex (finCongr h)
          (VectorBundleOrientation.complex (CharacterLine χ)
            (AssociatedBundle G P (CharacterLine χ))) x ∧
        b 1 = Complex.I • b 0 := by
  have := VectorBundle.finiteDimensional ℂ (CharacterLine χ)
    (AssociatedBundle G P (CharacterLine χ)) x
  obtain ⟨p⟩ := nonempty_fiber_of_nonempty G P x
  -- A principal frame `p` identifies the fibre with `ℂ`, complex linearly and isometrically.
  let f : ℂ ≃ₗ[ℂ] AssociatedBundle G P (CharacterLine χ) x :=
    (CharacterLine.toComplex χ).symm.toLinearEquiv.trans
      (mkContinuousLinearEquiv ℂ G p).toLinearEquiv
  -- The line of a character is `ℂ` with its norm.
  let ε : ℂ ≃ₗᵢ[ℝ] CharacterLine χ :=
    { toLinearEquiv := (CharacterLine.toComplex χ).symm.toLinearEquiv.restrictScalars ℝ
      norm_map' := fun _ ↦ rfl }
  let e := ε.trans (mkLinearIsometryEquiv ℝ G p)
  refine ⟨Complex.orthonormalBasisOneI.map e, ?_, ?_⟩
  · have hb : (Complex.orthonormalBasisOneI.map e).toBasis =
        Complex.basisOneI.map (f.restrictScalars ℝ) := by
      ext i
      simp [e, ε, f]
    rw [hb, Basis.orientation_map, ← Complex.orientation,
      VectorBundleOrientation.reindex_apply, VectorBundleOrientation.complex_apply,
      Orientation.reindex_finCongr_reindex_finCongr, ← reindex_complexOrientation_complex,
      Orientation.map_reindex, f.map_complexOrientation,
      Orientation.reindex_finCongr_reindex_finCongr]
  · have h1 : f Complex.I = Complex.I • f 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    simpa [e, ε, f] using h1

end AssociatedBundle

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
  lineFirstChernClass (CharacterLine χ) (AssociatedBundle G P (CharacterLine χ))
    (CharacterLine.finrank_eq_one χ)

/-- The first Chern class of the line of a character is that of the associated line bundle. -/
theorem characterFirstChernClass_def (χ : G →ₜ* Circle) :
    characterFirstChernClass P χ =
      lineFirstChernClass (CharacterLine χ) (AssociatedBundle G P (CharacterLine χ))
        (CharacterLine.finrank_eq_one χ) :=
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
  exact complexEulerClass_eq_of_fiberwise (finrank_self ℂ) (CharacterLine.finrank_eq_one χ)
    (Extend.continuous_associatedEquivOfEquivariant (P := P) (χ : G →* Circle) (map_continuous χ)
      (CharacterLine.toComplex χ) CharacterLine.toComplex_smul)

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
  refine complexEulerClass_eq_singularCohomologyMap_of_fiberwise (F := CharacterLine χ)
    (E := AssociatedBundle G P (CharacterLine χ)) (F' := CharacterLine χ)
    (E' := AssociatedBundle G ((f : B' → B) *ᵖ P) (CharacterLine χ)) (g := f)
    (CharacterLine.finrank_eq_one χ) (CharacterLine.finrank_eq_one χ)
    (φ := fun y ↦ AssociatedBundle.pullbackContinuousLinearEquiv ℂ f y) ?_
  have h := (Pullback.continuous_lift (CharacterLine χ) (AssociatedBundle G P (CharacterLine χ))
    f).comp
      (AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := CharacterLine χ) f).continuous
  refine h.congr fun v ↦ ?_
  rw [Function.comp_apply, AssociatedBundle.pullbackHomeomorph_apply]
  exact (Pullback.lift_mk (F := CharacterLine χ) _ _ _).trans (congrArg (TotalSpace.mk _)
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
