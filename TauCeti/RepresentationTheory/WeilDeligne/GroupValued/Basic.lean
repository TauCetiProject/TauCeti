/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.InvariantDerivation
public import TauCeti.Algebra.Coalgebra.Comodule.Dual
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
public import TauCeti.RepresentationTheory.WeilDeligne.Operations
import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Dual
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct
import TauCeti.Algebra.AlgebraicGroup.Tangent.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Tangent.Equivariance
import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Comodule
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.Equivariance

/-!
# Weil–Deligne parameters with values in an affine group

Let `G` be an affine group over a field `E`, given by its coordinate Hopf algebra `H`, and let `W`
be a group with a topology and a degree homomorphism `deg`, such as the Weil group of a local field
with residue field of cardinality `q`. A **Weil–Deligne parameter with values in `G`** is a pair
`(φ, N)` of a homomorphism `φ : W → G(E)` with open kernel and a nilpotent tangent vector
`N ∈ Lie G` at the identity such that

`Ad(φ(w)) N = q ^ deg w • N`.

Nilpotent means that the invariant derivation of `H` attached to `N` is locally nilpotent, that is
that `N` acts nilpotently on every finite-dimensional representation of `G`. No semisimplicity
of `φ` is assumed.

The group `G` need not be connected. For a local Langlands parameter it is the L-group, the
semidirect product of the dual group by a finite Galois group `Γ`, and `φ` includes the projection
to `Γ`. That the projection is the given one is a condition on `φ` which is not part of the data
here. The structure `TauCeti.CrossedWeilDeligneParameter` keeps `Γ` separate and records a crossed
cocycle instead of `φ`. Its group, module and cone are arbitrary, whereas here they come from an
affine group, so that a parameter can be composed with the algebraic representations of `G`.

The **composite** with a finite-dimensional algebraic representation `ρ : G → GL(M)`, a comodule `M`
over `H`, is the linear parameter `ρ ∘ (φ, N) = (M, ρ ∘ φ, dρ(N))`. It is functorial in `ρ` and
compatible with direct sums, tensor products and duals. The case `G = GLₙ`, in which a
linear parameter with a basis gives a parameter with values in `G`, is treated in
`TauCeti.RepresentationTheory.WeilDeligne.AlgebraicComposition`.

## Main definitions

* `TauCeti.GroupWeilDeligneParameter`: Weil–Deligne parameters with values in an affine group.
* `TauCeti.GroupWeilDeligneParameter.algebraicComp`: the composite with an algebraic representation.
* `TauCeti.GroupWeilDeligneParameter.algebraicCompMap`: the morphism of composites given by a
  morphism of representations.
* `TauCeti.GroupWeilDeligneParameter.conj`: the conjugate of a parameter by a point of the group.
* `TauCeti.GroupWeilDeligneParameter.map`: the image of a parameter under a morphism of groups.
* `TauCeti.GroupWeilDeligneParameter.codRestrict`: a parameter whose values and monodromy come from
  a closed subgroup, as a parameter with values in that subgroup.
* `TauCeti.GroupWeilDeligneParameter.centralTwist`: the product of the homomorphism with a
  homomorphism to the centre of the group.

## Main results

* `TauCeti.GroupWeilDeligneParameter.finite_image_algebraicComp_r_ker`: composition preserves
  finiteness of the inertia image.
* `TauCeti.GroupWeilDeligneParameter.algebraicComp_prod`, `.algebraicComp_tensor`,
  `.algebraicComp_dual`: composites with direct sums, tensor products and duals of representations.
* `TauCeti.GroupWeilDeligneParameter.algebraicCompConjIso`: conjugate parameters have isomorphic
  composites.
* `TauCeti.GroupWeilDeligneParameter.map_algebraicComp_eq_algebraicComp_corestrict`: the composite
  of an image is the composite with the restricted representation.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.1.
* W. T. Gan, M. Harris, W. Sawin, *Local parameters of supercuspidal representations*, §3.1.
-/

public section

noncomputable section

namespace TauCeti

open Comodule WithConv
open scoped TensorProduct

variable {E W H : Type*} [Field E] [Group W] [TopologicalSpace W] [CommRing H] [HopfAlgebra E H]

variable (E W H) in
/-- A **Weil–Deligne parameter with values in the affine group `G`** with coordinate Hopf algebra
`H` over `E`: a homomorphism `φ : W → G(E)` with open kernel and a tangent vector `N` at the
identity, whose invariant derivation is locally nilpotent, with `Ad(φ(w)) N = q ^ deg w • N`. -/
@[ext]
structure GroupWeilDeligneParameter (deg : W →* Multiplicative ℤ) (q : ℕ) where
  /-- The homomorphism to the points of the group. -/
  φ : W →* WithConv (H →ₐ[E] E)
  /-- The homomorphism has open kernel. -/
  isOpen_ker : IsOpen (φ.ker : Set W)
  /-- The monodromy, a tangent vector at the identity. -/
  N : Derivation E H (Bialgebra.CounitAlgebra E H E)
  /-- The monodromy is nilpotent. -/
  exists_iterate_N (h : H) : ∃ n, (Bialgebra.leftInvariantDerivation N)^[n] h = 0
  /-- An element `w` scales the monodromy by `q ^ deg w`. -/
  adDerivation_N (w : W) :
    Derivation.adDerivation E ((Bialgebra.CounitAlgebra.pointsMulEquiv E H E).symm (φ w)) N =
      (q : E) ^ (deg w).toAdd • N

namespace GroupWeilDeligneParameter

variable [SeparatelyContinuousMul W] {deg : W →* Multiplicative ℤ} {q : ℕ}

/-! ### Composition with an algebraic representation -/

section Comp

variable (D : GroupWeilDeligneParameter E W H deg q) (M : Type*) [AddCommGroup M] [Module E M]
  [Comodule E H M] [FiniteDimensional E M]

/-- **The composite `ρ ∘ (φ, N) = (M, ρ ∘ φ, dρ(N))`** of a parameter with values in an affine group
with an algebraic representation `ρ` on `M`. -/
def algebraicComp : WeilDeligneParameter E W M deg q where
  r := (basePointsRepresentation M).comp D.φ
  isOpen_ker := Subgroup.isOpen_mono
    ((D.φ.ker_le_comap _).trans (MonoidHom.comap_ker _ _).le) D.isOpen_ker
  N := differential (R := E) (H := H) (M := M) D.N
  isNilpotent_N :=
    isNilpotent_differential_of_finite_of_forall_exists_iterate_leftInvariantDerivation_eq_zero
      D.exists_iterate_N
  conj_N w := by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, map_inv,
      basePointsRepresentation_mul_differential_mul, D.adDerivation_N, map_smul]

/-- An element `w` acts on the composite by `ρ(φ(w))`. -/
@[simp]
theorem algebraicComp_r (w : W) : (D.algebraicComp M).r w = basePointsRepresentation M (D.φ w) :=
  (rfl)

/-- The monodromy of the composite is `dρ(N)`. -/
@[simp]
theorem algebraicComp_N : (D.algebraicComp M).N = differential (R := E) (H := H) (M := M) D.N :=
  (rfl)

/-- The representation `ρ ∘ φ` depends only on `φ`. -/
theorem algebraicComp_r_congr {D D' : GroupWeilDeligneParameter E W H deg q} (hφ : D'.φ = D.φ) :
    (D'.algebraicComp M).r = (D.algebraicComp M).r :=
  MonoidHom.ext fun w ↦ by rw [algebraicComp_r, algebraicComp_r, hφ]

/-- The composite of a parameter with finite inertia image has finite inertia image. -/
theorem finite_image_algebraicComp_r_ker {D : GroupWeilDeligneParameter E W H deg q}
    (hI : (D.φ '' (deg.ker : Set W)).Finite) :
    ((D.algebraicComp M).r '' (deg.ker : Set W)).Finite := by
  simpa only [Set.image_image, ← algebraicComp_r] using hI.image (basePointsRepresentation M)

variable {M} {M' M'' : Type*} [AddCommGroup M'] [Module E M'] [Comodule E H M']
  [FiniteDimensional E M'] [AddCommGroup M''] [Module E M''] [Comodule E H M'']
  [FiniteDimensional E M'']

/-- **Composition is functorial in the representation**: a morphism of algebraic representations is
a morphism between the composites. -/
def algebraicCompMap (f : Comodule.Hom E H M M') :
    WeilDeligneParameter.Hom (D.algebraicComp M) (D.algebraicComp M') where
  toLinearMap := f.toLinearMap
  isIntertwining' w := LinearMap.ext fun m ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, algebraicComp_r, algebraicComp_r]
    exact f.map_basePointsRepresentation (D.φ w) m
  comp_N := LinearMap.ext fun m ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, algebraicComp_N, algebraicComp_N]
    exact f.map_differential D.N m

@[simp]
theorem algebraicCompMap_apply (f : Comodule.Hom E H M M') (m : M) :
    D.algebraicCompMap f m = f m :=
  (rfl)

/-- The identity of a representation gives the identity of the composite. -/
-- Simplify before `ComoduleCat.ofHom_id` rewrites the identity in categorical form.
@[simp↓]
theorem algebraicCompMap_id :
    D.algebraicCompMap (Comodule.Hom.id (R := E) (C := H) (M := M)) =
      WeilDeligneParameter.Hom.id _ :=
  WeilDeligneParameter.Hom.ext (LinearMap.ext fun m ↦
    (Comodule.Hom.id_apply E H M m).trans (WeilDeligneParameter.Hom.id_apply m).symm)

/-- A composite of morphisms of representations gives the composite of the morphisms. -/
@[simp]
theorem algebraicCompMap_comp (g : Comodule.Hom E H M' M'') (f : Comodule.Hom E H M M') :
    D.algebraicCompMap (g.comp f) = (D.algebraicCompMap g).comp (D.algebraicCompMap f) :=
  WeilDeligneParameter.Hom.ext (LinearMap.ext fun m ↦ by simp)

variable (M M')

/-- The composite with a direct sum of representations is the direct sum of the composites. -/
theorem algebraicComp_prod :
    letI : Comodule E H (M × M') := Comodule.Prod
    D.algebraicComp (M × M') = (D.algebraicComp M).prod (D.algebraicComp M') := by
  let _ : Comodule E H (M × M') := Comodule.Prod
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) (LinearMap.ext fun x ↦ ?_)
  · rw [WeilDeligneParameter.prod_r, Representation.prod_apply, algebraicComp_r,
      algebraicComp_r, algebraicComp_r, basePointsRepresentation_prod]
  · rw [WeilDeligneParameter.prod_N, algebraicComp_N, algebraicComp_N, algebraicComp_N,
      differential_prod, LinearMap.prodMap_apply]

/-- The composite with a tensor product of representations is the tensor product of the
composites. -/
theorem algebraicComp_tensor :
    letI : Comodule E H (M ⊗[E] M') := Comodule.tensor _ _ _ _
    D.algebraicComp (M ⊗[E] M') = (D.algebraicComp M).tensor (D.algebraicComp M') := by
  let _ : Comodule E H (M ⊗[E] M') := Comodule.tensor _ _ _ _
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ TensorProduct.ext' fun x y ↦ ?_) ?_
  · rw [WeilDeligneParameter.tensor_r, Representation.tprod_apply, TensorProduct.map_tmul,
      algebraicComp_r, algebraicComp_r, algebraicComp_r, basePointsRepresentation_tensor_tmul]
  · rw [WeilDeligneParameter.tensor_N, algebraicComp_N, algebraicComp_N, algebraicComp_N,
      differential_tensor]

/-- The composite with the dual of a representation is the dual of the composite. -/
theorem algebraicComp_dual :
    letI : Comodule E H (Module.Dual E M) := Comodule.dual _ _ _
    D.algebraicComp (Module.Dual E M) = (D.algebraicComp M).dual := by
  let _ : Comodule E H (Module.Dual E M) := Comodule.dual _ _ _
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ LinearMap.ext fun l ↦
    LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun l ↦ LinearMap.ext fun x ↦ ?_)
  · rw [WeilDeligneParameter.dual_r, Representation.dual_apply, algebraicComp_r,
      algebraicComp_r, map_inv, basePointsRepresentation_dual_apply, Module.Dual.transpose_apply,
      LinearMap.comp_apply]
  · rw [WeilDeligneParameter.dual_N, algebraicComp_N, algebraicComp_N, differential_dual_apply,
      LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.dualMap_apply]

end Comp

/-! ### Morphisms of groups -/

section Map

variable {H' H'' : Type*} [CommRing H'] [HopfAlgebra E H'] [CommRing H''] [HopfAlgebra E H'']

/-- **The image of a parameter under a morphism of affine groups** `G → G'`, given by the bialgebra
map `f` of coordinate algebras: the homomorphism is composed with the morphism on points, and the
monodromy is mapped by its differential. -/
def map (f : H' →ₐc[E] H) (D : GroupWeilDeligneParameter E W H deg q) :
    GroupWeilDeligneParameter E W H' deg q where
  φ := (BialgHom.mapDomain f).comp D.φ
  isOpen_ker := Subgroup.isOpen_mono
    ((D.φ.ker_le_comap _).trans (MonoidHom.comap_ker _ _).le) D.isOpen_ker
  N := derivationComp f D.N
  exists_iterate_N :=
    f.exists_iterate_leftInvariantDerivation_derivationComp_eq_zero D.N D.exists_iterate_N
  adDerivation_N w := by
    have h := derivationComp_adDerivation (B := E) f
      ((Bialgebra.CounitAlgebra.pointsMulEquiv E H E).symm (D.φ w)) D.N
    rw [D.adDerivation_N, map_smul] at h
    rw [h, MonoidHom.comp_apply, Bialgebra.CounitAlgebra.mapDomain_pointsMulEquiv_symm_apply]

variable (f : H' →ₐc[E] H) (D : GroupWeilDeligneParameter E W H deg q)

@[simp]
theorem map_φ (w : W) : (D.map f).φ w = BialgHom.mapDomain f (D.φ w) :=
  (rfl)

@[simp]
theorem map_N : (D.map f).N = derivationComp f D.N :=
  (rfl)

@[simp]
theorem map_id : D.map (BialgHom.id E H) = D :=
  GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ by simp) (by simp)

/-- The image under a composite of morphisms is the image of the image. -/
@[simp]
theorem map_map (f' : H'' →ₐc[E] H') : (D.map f).map f' = D.map (f.comp f') :=
  GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦
    (DFunLike.congr_fun (BialgHom.mapDomain_comp f f') (D.φ w)).symm) <| by
    rw [map_N, map_N, map_N, derivationComp_comp, LinearMap.comp_apply]

/-- **Composition is associative**: the composite of the image of `D` under `G → G'` with a
representation of `G'` is the composite of `D` with the representation restricted to `G`. -/
theorem map_algebraicComp_eq_algebraicComp_corestrict (M : Type*) [AddCommGroup M]
    [Module E M] [Comodule E H' M] [FiniteDimensional E M] :
    letI : Comodule E H M := Corestrict f.toCoalgHom
    (D.map f).algebraicComp M = D.algebraicComp M := by
  let _ : Comodule E H M := Corestrict f.toCoalgHom
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) (LinearMap.ext fun m ↦ ?_)
  · rw [algebraicComp_r, algebraicComp_r, map_φ, basePointsRepresentation_corestrict]
  · rw [algebraicComp_N, algebraicComp_N, map_N, differential_corestrict]

end Map

/-! ### Parameters with values in a closed subgroup -/

section CodRestrict

variable {K : Type*} [CommRing K] [HopfAlgebra E K] {f : H →ₐc[E] K}

/-- Along a closed immersion of affine groups, given by a surjective map of coordinate algebras, a
parameter is determined by its image. -/
theorem map_injective (hf : Function.Surjective f) :
    Function.Injective (map f : GroupWeilDeligneParameter E W K deg q → _) := fun D D' h ↦
  GroupWeilDeligneParameter.ext
    (MonoidHom.ext fun w ↦ BialgHom.mapDomain_injective_of_surjective f hf <| by
      rw [← map_φ, ← map_φ, h])
    (derivationComp_injective_of_surjective f hf <| by rw [← map_N, ← map_N, h])

/-- The **restriction of the codomain** of a parameter to a closed subgroup, whose inclusion is
given by a surjective map `f` of coordinate algebras: if every `φ(w)` is a point of the subgroup and
`N` is tangent to it, then `(φ, N)` is a parameter with values in the subgroup. -/
noncomputable def codRestrict (D : GroupWeilDeligneParameter E W H deg q)
    (hf : Function.Surjective f) (hφ : ∀ w, D.φ w ∈ (BialgHom.mapDomain (A := E) f).range)
    (hN : D.N ∈ Set.range (derivationComp (B := E) f)) :
    GroupWeilDeligneParameter E W K deg q :=
  have hinj := BialgHom.mapDomain_injective_of_surjective (A := E) f hf
  let φ : W →* WithConv (K →ₐ[E] E) :=
    (MonoidHom.ofInjective hinj).symm.toMonoidHom.comp (D.φ.codRestrict _ hφ)
  have hφ' (w : W) : BialgHom.mapDomain f (φ w) = D.φ w :=
    MonoidHom.apply_ofInjective_symm hinj ⟨D.φ w, hφ w⟩
  { φ := φ
    isOpen_ker := Subgroup.isOpen_mono (fun w hw ↦ MonoidHom.mem_ker.2 <| hinj <| by
      rw [hφ', MonoidHom.mem_ker.1 hw, map_one]) D.isOpen_ker
    N := hN.choose
    exists_iterate_N := f.exists_iterate_leftInvariantDerivation_eq_zero_of_surjective hf _ <| by
      rw [hN.choose_spec]
      exact D.exists_iterate_N
    adDerivation_N w := derivationComp_injective_of_surjective f hf <| by
      rw [derivationComp_adDerivation, Bialgebra.CounitAlgebra.mapDomain_pointsMulEquiv_symm_apply,
        hφ', hN.choose_spec, D.adDerivation_N, map_smul, hN.choose_spec] }

-- This is not a `simp` lemma: `BialgHom.mapDomain_apply` rewrites the left-hand side first.
/-- In the ambient group, the homomorphism of the restriction of `D` to a closed subgroup has the
values of `D`. -/
theorem mapDomain_codRestrict_φ (D : GroupWeilDeligneParameter E W H deg q)
    (hf : Function.Surjective f) (hφ : ∀ w, D.φ w ∈ (BialgHom.mapDomain (A := E) f).range)
    (hN : D.N ∈ Set.range (derivationComp (B := E) f)) (w : W) :
    BialgHom.mapDomain f ((D.codRestrict hf hφ hN).φ w) = D.φ w :=
  -- By definition, `(D.codRestrict hf hφ hN).φ w` is the preimage of `D.φ w` under `mapDomain f`.
  MonoidHom.apply_ofInjective_symm
    (BialgHom.mapDomain_injective_of_surjective (A := E) f hf) ⟨D.φ w, hφ w⟩

/-- In the Lie algebra of the ambient group, the monodromy of the restriction of `D` to a closed
subgroup is the monodromy of `D`. -/
@[simp]
theorem derivationComp_codRestrict_N (D : GroupWeilDeligneParameter E W H deg q)
    (hf : Function.Surjective f) (hφ : ∀ w, D.φ w ∈ (BialgHom.mapDomain (A := E) f).range)
    (hN : D.N ∈ Set.range (derivationComp (B := E) f)) :
    derivationComp f (D.codRestrict hf hφ hN).N = D.N :=
  -- By definition, `(D.codRestrict hf hφ hN).N` is a chosen preimage of `D.N`.
  hN.choose_spec

/-- The image in the ambient group of the restriction of a parameter to a closed subgroup is the
parameter itself. -/
@[simp]
theorem map_codRestrict (D : GroupWeilDeligneParameter E W H deg q) (hf : Function.Surjective f)
    (hφ : ∀ w, D.φ w ∈ (BialgHom.mapDomain (A := E) f).range)
    (hN : D.N ∈ Set.range (derivationComp (B := E) f)) : (D.codRestrict hf hφ hN).map f = D :=
  GroupWeilDeligneParameter.ext
    (MonoidHom.ext fun w ↦ (map_φ f _ w).trans (mapDomain_codRestrict_φ D hf hφ hN w))
    ((map_N f _).trans (derivationComp_codRestrict_N D hf hφ hN))

/-- A parameter with values in a closed subgroup is the restriction of its image. -/
@[simp]
theorem codRestrict_map (D : GroupWeilDeligneParameter E W K deg q) (hf : Function.Surjective f)
    (hφ : ∀ w, (D.map f).φ w ∈ (BialgHom.mapDomain (A := E) f).range :=
      fun w ↦ ⟨D.φ w, (map_φ f D w).symm⟩)
    (hN : (D.map f).N ∈ Set.range (derivationComp (B := E) f) := ⟨D.N, (map_N f D).symm⟩) :
    (D.map f).codRestrict hf hφ hN = D :=
  map_injective hf (map_codRestrict _ hf hφ hN)

end CodRestrict

/-! ### Conjugation -/

section Conj

variable (D : GroupWeilDeligneParameter E W H deg q)

/-- The **conjugate** `(g φ g⁻¹, Ad(g) N)` of a parameter by a point `g` of the group: its image
under the inner automorphism given by `g`. -/
def conj (g : WithConv (H →ₐ[E] E)) : GroupWeilDeligneParameter E W H deg q :=
  D.map (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom

@[simp]
theorem conj_φ (g : WithConv (H →ₐ[E] E)) (w : W) : (D.conj g).φ w = g * D.φ w * g⁻¹ := by
  rw [conj, map_φ, HopfAlgebra.mapDomain_pointConjugationBialgEquiv, Algebra.ofId_self,
    AlgHom.mapValue_id, MonoidHom.id_apply]

@[simp]
theorem conj_N (g : WithConv (H →ₐ[E] E)) :
    (D.conj g).N =
      Derivation.adDerivation E ((Bialgebra.CounitAlgebra.pointsMulEquiv E H E).symm g) D.N := by
  rw [conj, map_N, derivationComp_pointConjugationBialgEquiv,
    Derivation.mapValue_ofId_eq_pointInCounitAlgebra,
    Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm]

@[simp]
theorem conj_one : D.conj 1 = D :=
  GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ by simp) <| by
    rw [conj_N, map_one, ← Derivation.adRepresentation_apply, map_one, one_apply_eq_self]

theorem conj_mul (g h : WithConv (H →ₐ[E] E)) : D.conj (g * h) = (D.conj h).conj g :=
  GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ by simp [mul_assoc]) <| by
    simp only [conj_N, map_mul, ← Derivation.adRepresentation_apply, mul_apply_eq_comp]

variable {D} in
/-- Finiteness of the inertia image is invariant under conjugation. -/
theorem finite_image_conj_φ_ker (hI : (D.φ '' (deg.ker : Set W)).Finite)
    (g : WithConv (H →ₐ[E] E)) : ((D.conj g).φ '' (deg.ker : Set W)).Finite := by
  simpa only [Set.image_image, ← conj_φ] using hI.image fun x ↦ g * x * g⁻¹

variable {D} in
/-- Let `S` be a subgroup of the points such that every conjugate of `D` by a point of `S` which has
the same homomorphism as `D'` is conjugate to `D'` by a point of `S`. Then `D` and `D'` are
conjugate by a point of `S` exactly when their homomorphisms are. -/
theorem exists_conj_eq_iff_of_forall_conj {D' : GroupWeilDeligneParameter E W H deg q}
    {S : Subgroup (WithConv (H →ₐ[E] E))}
    (h : ∀ g ∈ S, D'.φ = (D.conj g).φ → ∃ g' ∈ S, (D.conj g).conj g' = D') :
    (∃ g ∈ S, D.conj g = D') ↔ ∃ g ∈ S, ∀ w, D'.φ w = g * D.φ w * g⁻¹ := by
  refine ⟨fun ⟨g, hg, hD⟩ ↦ ⟨g, hg, fun w ↦ by rw [← hD, conj_φ]⟩, fun ⟨g, hg, hφ⟩ ↦ ?_⟩
  obtain ⟨g', hg', hD⟩ := h g hg (MonoidHom.ext fun w ↦ by rw [hφ, conj_φ])
  exact ⟨g' * g, mul_mem hg' hg, by rw [conj_mul, hD]⟩

/-- **Conjugate parameters have isomorphic composites**: for an algebraic representation `ρ` on `M`,
the automorphism `ρ(g)` is an isomorphism from the composite of `D` to that of its conjugate
by `g`. -/
def algebraicCompConjIso (g : WithConv (H →ₐ[E] E)) (M : Type*) [AddCommGroup M] [Module E M]
    [Comodule E H M] [FiniteDimensional E M] :
    WeilDeligneParameter.Iso (D.algebraicComp M) ((D.conj g).algebraicComp M) :=
  WeilDeligneParameter.Iso.ofBijective
    { toLinearMap := basePointsRepresentation M g
      isIntertwining' w := by
        rw [algebraicComp_r, algebraicComp_r, conj_φ, ← Module.End.mul_eq_comp,
          ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, inv_mul_cancel_right]
      comp_N := by
        rw [algebraicComp_N, algebraicComp_N, conj_N, ← Module.End.mul_eq_comp,
          ← Module.End.mul_eq_comp, basePointsRepresentation_mul_differential] }
    ((Module.End.isUnit_iff _).1 ((Group.isUnit g).map (basePointsRepresentation M)))

@[simp]
theorem algebraicCompConjIso_apply (g : WithConv (H →ₐ[E] E)) (M : Type*) [AddCommGroup M]
    [Module E M] [Comodule E H M] [FiniteDimensional E M] (m : M) :
    D.algebraicCompConjIso g M m = basePointsRepresentation M g m :=
  congrFun (WeilDeligneParameter.Iso.coe_ofBijective _ _) m

/-- The image of a conjugate is the conjugate of the image. -/
theorem map_conj {H' : Type*} [CommRing H'] [HopfAlgebra E H'] (f : H' →ₐc[E] H)
    (g : WithConv (H →ₐ[E] E)) :
    (D.conj g).map f = (D.map f).conj (BialgHom.mapDomain f g) :=
  GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ by
    rw [map_φ, conj_φ, conj_φ, map_φ, map_mul, map_mul, map_inv]) <| by
    rw [map_N, conj_N, derivationComp_adDerivation,
      Bialgebra.CounitAlgebra.mapDomain_pointsMulEquiv_symm_apply, conj_N, map_N]

end Conj

/-! ### Central twists -/

section CentralTwist

open scoped IsMulCommutative

variable (D : GroupWeilDeligneParameter E W H deg q)

/-- The **central twist** `(z φ, N)` of a parameter by a homomorphism `z` with open kernel from `W`
to the centre of the group: the homomorphism is `w ↦ z(w) φ(w)`, and the monodromy is unchanged.
The centre is that of the group scheme: its points stay central after every change of coefficients
(`TauCeti.HopfAlgebra.center`), so they act trivially on the Lie algebra. -/
def centralTwist (z : W →* HopfAlgebra.center E H E) (hz : IsOpen (z.ker : Set W)) :
    GroupWeilDeligneParameter E W H deg q where
  φ := HopfAlgebra.centralTwist z D.φ
  isOpen_ker := Subgroup.isOpen_mono (H₁ := z.ker ⊓ D.φ.ker)
    (fun w hw ↦ by
      rw [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker] at hw
      rw [MonoidHom.mem_ker, HopfAlgebra.centralTwist_apply, hw.1, hw.2, OneMemClass.coe_one,
        one_mul])
    (by rw [Subgroup.coe_inf]; exact hz.inter D.isOpen_ker)
  N := D.N
  exists_iterate_N := D.exists_iterate_N
  adDerivation_N w := by
    rw [HopfAlgebra.centralTwist_apply, map_mul,
      ← Derivation.adRepresentation_apply, map_mul, mul_apply_eq_comp]
    simp only [Derivation.adRepresentation_apply]
    rw [D.adDerivation_N, ← Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm,
      ← Derivation.mapValue_ofId_eq_pointInCounitAlgebra,
      Derivation.adDerivation_eq_self_of_isCentralPoint _
        ((HopfAlgebra.mem_center.1 (z w).property).mapValue _)]

variable (z z' : W →* HopfAlgebra.center E H E) (hz : IsOpen (z.ker : Set W))
  (hz' : IsOpen (z'.ker : Set W))

/-- The homomorphism of a central twist. -/
@[simp]
theorem centralTwist_φ (w : W) : (D.centralTwist z hz).φ w = z w * D.φ w :=
  HopfAlgebra.centralTwist_apply z D.φ w

/-- A central twist does not change the monodromy. -/
@[simp]
theorem centralTwist_N : (D.centralTwist z hz).N = D.N :=
  (rfl)

/-- The twist by the trivial homomorphism is the identity. -/
@[simp]
theorem centralTwist_one (h1 : IsOpen ((1 : W →* HopfAlgebra.center E H E).ker : Set W)) :
    D.centralTwist 1 h1 = D :=
  GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ by simp) (centralTwist_N D 1 h1)

/-- Twisting by `z` and then by `z'` is twisting by `z' * z`. -/
@[simp]
theorem centralTwist_centralTwist :
    (D.centralTwist z hz).centralTwist z' hz' =
      D.centralTwist (z' * z)
        (Subgroup.isOpen_mono (MonoidHom.ker_inf_ker_le_ker_mul z' z) (hz'.inter hz)) :=
  GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ by simp [mul_assoc]) <| by
    simp only [centralTwist_N]

/-- Twisting by `z` and then by `z⁻¹` gives back the parameter. -/
theorem centralTwist_centralTwist_inv (hzi : IsOpen ((z⁻¹).ker : Set W)) :
    (D.centralTwist z hz).centralTwist z⁻¹ hzi = D :=
  GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ by simp) <| by simp only [centralTwist_N]

/-- Central twists commute with conjugation. -/
@[simp]
theorem conj_centralTwist (g : WithConv (H →ₐ[E] E)) :
    (D.centralTwist z hz).conj g = (D.conj g).centralTwist z hz :=
  GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ by
    simp only [conj_φ, centralTwist_φ, ← mul_assoc,
      ((HopfAlgebra.mem_center.1 (z w).property).commute g).eq]) <| by
    simp only [conj_N, centralTwist_N]

end CentralTwist

end GroupWeilDeligneParameter

end TauCeti
