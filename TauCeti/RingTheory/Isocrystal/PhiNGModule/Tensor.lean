/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.SemilinearTensor
public import TauCeti.RingTheory.Isocrystal.PhiNGModule
import TauCeti.Algebra.Group.Submonoid.MulAction

/-!
# Tensor products of `(φ, N, G)`-modules and the lax monoidal structure of coinduction

The tensor product of two `(φ, N, G)`-modules `D` and `D'` (`TauCeti.PhiNGModule`) is the
`L`-vector space `D ⊗[L] D'` with

* the Frobenius `φ ⊗ φ'`, again bijective and `σ`-semilinear;
* the monodromy `N ⊗ 1 + 1 ⊗ N'`, which again satisfies `N φ = c φ N`;
* the diagonal action `g • (x ⊗ y) = (g • x) ⊗ (g • y)` of `G`, which is semilinear and commutes
  with both operators.

The diagonal action lives on the type synonym `TauCeti.SemilinearTensor L D D'` of `D ⊗[L] D'`.
The tensor product of two morphisms is a morphism, and the symmetry, the unitors (for the unit
module `TauCeti.PhiNGModule.tensorUnit`) and the associator of `L`-vector spaces are morphisms.
This is the tensor structure of Fontaine's category of `(φ, N, G_K)`-modules, on the `D_pst`
component of the filtered discrete modules of Betts and Stix.

Coinduction from a submonoid `H` of `G` (`TauCeti.PhiNGModule.coind`) is right adjoint to
restriction, which is compatible with tensor products. Hence coinduction is lax monoidal: the
morphism `TauCeti.PhiNGModule.coindTensorHom`,
`coind M ⊗ coind M' → coind (M ⊗ M')`, `ψ ⊗ χ ↦ (g ↦ ψ g ⊗ χ g)`, corresponds under Frobenius
reciprocity to the tensor product of the two evaluations at `1`, and the morphism
`TauCeti.PhiNGModule.coindUnitHom`, `L → coind L`, `a ↦ (g ↦ g • a)`, corresponds to the
identity. These maps are natural, symmetric, associative and unital. They are not isomorphisms in
general: for `H` of finite index `r ≥ 2` in `G`, `coind L ⊗ coind L` has dimension `r²` over `L`
while `coind (L ⊗ L)` has dimension `r`. These dimension counts are not formalized here.

## Main definitions

* `TauCeti.PhiNGModule.tensor M M'`: the tensor product of two `(φ, N, G)`-modules.
* `TauCeti.PhiNGModule.coindTensorHom`: the morphism `coind M ⊗ coind M' → coind (M ⊗ M')`.
* `TauCeti.PhiNGModule.coindUnitHom`: the morphism from the unit to the coinduced unit.

## Main results

* `TauCeti.PhiNGModule.map_mem_homSubmodule_tensor`: the tensor product of two morphisms is a
  morphism.
* `TauCeti.PhiNGModule.comm_mem_homSubmodule`, `TauCeti.PhiNGModule.lid_mem_homSubmodule`,
  `TauCeti.PhiNGModule.rid_mem_homSubmodule`, `TauCeti.PhiNGModule.assoc_mem_homSubmodule`: the
  symmetry, unitors and associator are morphisms.
* `TauCeti.PhiNGModule.coindTensorHom_naturality`, `TauCeti.PhiNGModule.coindTensorHom_comm`,
  `TauCeti.PhiNGModule.coindTensorHom_assoc`, `TauCeti.PhiNGModule.coindTensorHom_lid`,
  `TauCeti.PhiNGModule.coindTensorHom_rid`: coinduction is a lax symmetric monoidal functor.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque 223
  (1994), 321–347, §4.2.
* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, Definition 2.7 and
  §2.2.3 (induction is a lax tensor functor right adjoint to restriction).
-/

public section

namespace TauCeti

open SemilinearCoind (evalOne)

namespace PhiNGModule

variable {F L : Type*} [CommRing F] [Field L] [Algebra F L] {σ : L ≃ₐ[F] L} {c : L} {G : Type*}
  [Monoid G] [MulSemiringAction G L]
  {D D' D'' : Type*} [AddCommGroup D] [Module L D] [DistribMulAction G D] [SMulDistribClass G L D]
  [AddCommGroup D'] [Module L D'] [DistribMulAction G D'] [SMulDistribClass G L D']
  [AddCommGroup D''] [Module L D''] [DistribMulAction G D''] [SMulDistribClass G L D'']

section Tensor

/-- The **tensor product** of two `(φ, N, G)`-modules: `D ⊗[L] D'` with the Frobenius `φ ⊗ φ'`,
the monodromy `N ⊗ 1 + 1 ⊗ N'` and the diagonal action of `G`. -/
def tensor (M : PhiNGModule σ c G D) (M' : PhiNGModule σ c G D') :
    PhiNGModule σ c G (SemilinearTensor L D D') where
  frobenius := SemilinearTensor.map L M.frobenius M'.frobenius
  frobenius_bijective :=
    haveI : RingHomInvPair (σ : L →+* L) (σ.symm : L →+* L) :=
      RingHomInvPair.of_ringEquiv σ.toRingEquiv
    haveI : RingHomInvPair (σ.symm : L →+* L) (σ : L →+* L) :=
      RingHomInvPair.of_ringEquiv_symm σ.toRingEquiv
    SemilinearTensor.map_bijective L M.frobenius_bijective M'.frobenius_bijective
  monodromy := SemilinearTensor.map L M.monodromy LinearMap.id +
    SemilinearTensor.map L LinearMap.id M'.monodromy
  monodromy_frobenius z := by
    induction z with
    | tmul x y => simp [M.monodromy_frobenius, M'.monodromy_frobenius, smul_add]
    | add z z' hz hz' => simp only [map_add, hz, hz', smul_add]
  smul_frobenius g z := (SemilinearTensor.map_smul L (fun g x ↦ (M.smul_frobenius g x).symm)
    (fun g x ↦ (M'.smul_frobenius g x).symm) g z).symm
  smul_monodromy g z := by
    simp only [LinearMap.add_apply, smul_add]
    rw [SemilinearTensor.map_smul L (fun g x ↦ (M.smul_monodromy g x).symm) (fun _ _ ↦ rfl),
      SemilinearTensor.map_smul L (fun _ _ ↦ rfl) (fun g x ↦ (M'.smul_monodromy g x).symm)]

variable (M : PhiNGModule σ c G D) (M' : PhiNGModule σ c G D') (M'' : PhiNGModule σ c G D'')

@[simp]
theorem tensor_frobenius :
    (M.tensor M').frobenius = SemilinearTensor.map L M.frobenius M'.frobenius :=
  (rfl)

@[simp]
theorem tensor_monodromy :
    (M.tensor M').monodromy = SemilinearTensor.map L M.monodromy LinearMap.id +
      SemilinearTensor.map L LinearMap.id M'.monodromy :=
  (rfl)

variable [SMulCommClass G F L] [Module F D] [IsScalarTower F L D] [Module F D']
  [IsScalarTower F L D'] [Module F D''] [IsScalarTower F L D'']

omit [Module F D] [IsScalarTower F L D] [Module F D'] [IsScalarTower F L D'] in
/-- The **tensor product of two morphisms** of `(φ, N, G)`-modules is a morphism. -/
theorem map_mem_homSubmodule_tensor {E E' : Type*} [AddCommGroup E] [Module L E]
    [DistribMulAction G E] [SMulDistribClass G L E] [AddCommGroup E'] [Module L E']
    [DistribMulAction G E'] [SMulDistribClass G L E'] [Module F E] [IsScalarTower F L E]
    [Module F E'] [IsScalarTower F L E'] {N : PhiNGModule σ c G E} {N' : PhiNGModule σ c G E'}
    {f : D →ₗ[L] E} {f' : D' →ₗ[L] E'} (hf : f ∈ M.homSubmodule N) (hf' : f' ∈ M'.homSubmodule N') :
    SemilinearTensor.map L f f' ∈ (M.tensor M').homSubmodule (N.tensor N') := by
  obtain ⟨hf₁, hf₂, hf₃⟩ := mem_homSubmodule_iff.1 hf
  obtain ⟨hf₁', hf₂', hf₃'⟩ := mem_homSubmodule_iff.1 hf'
  refine mem_homSubmodule_iff.2 ⟨fun z ↦ ?_, fun z ↦ ?_, SemilinearTensor.map_smul L hf₃ hf₃'⟩
  · induction z with
    | tmul x y => simp [hf₁, hf₁']
    | add z z' hz hz' => simp only [map_add, hz, hz']
  · induction z with
    | tmul x y => simp [hf₂, hf₂']
    | add z z' hz hz' => simp only [map_add, hz, hz']

omit [Module F D] [IsScalarTower F L D] in
/-- The **symmetry** `x ⊗ y ↦ y ⊗ x` is a morphism of `(φ, N, G)`-modules. -/
theorem comm_mem_homSubmodule :
    (SemilinearTensor.comm L D D').toLinearMap ∈ (M.tensor M').homSubmodule (M'.tensor M) := by
  refine mem_homSubmodule_iff.2 ⟨fun z ↦ ?_, fun z ↦ ?_, fun g z ↦ SemilinearTensor.comm_smul g z⟩
  · induction z with
    | tmul x y => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
  · induction z with
    | tmul x y => simp [add_comm]
    | add z z' hz hz' => simp only [map_add, hz, hz']

omit [Module F D'] [IsScalarTower F L D'] [Module F D''] [IsScalarTower F L D''] in
/-- The **associator** `(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)` is a morphism of `(φ, N, G)`-modules. -/
theorem assoc_mem_homSubmodule :
    (SemilinearTensor.assoc L D D' D'').toLinearMap ∈
      ((M.tensor M').tensor M'').homSubmodule (M.tensor (M'.tensor M'')) := by
  refine mem_homSubmodule_iff.2 ⟨fun w ↦ ?_, fun w ↦ ?_, fun g w ↦ SemilinearTensor.assoc_smul g w⟩
  · induction w with
    | tmul u z =>
      induction u with
      | tmul x y => simp
      | add u u' hu hu' => simp only [SemilinearTensor.add_tmul, map_add, hu, hu']
    | add w w' hw hw' => simp only [map_add, hw, hw']
  · induction w with
    | tmul u z =>
      induction u with
      | tmul x y => simp [add_assoc]
      | add u u' hu hu' => simp only [SemilinearTensor.add_tmul, map_add, hu, hu']
    | add w w' hw hw' => simp only [map_add, hw, hw']

variable (hσ : ∀ (g : G) (a : L), g • σ a = σ (g • a))

/-- The **left unitor** `a ⊗ x ↦ a • x` is a morphism of `(φ, N, G)`-modules from the tensor
product with the unit module. -/
theorem lid_mem_homSubmodule :
    (SemilinearTensor.lid L D).toLinearMap ∈ ((tensorUnit c hσ).tensor M).homSubmodule M := by
  refine mem_homSubmodule_iff.2 ⟨fun z ↦ ?_, fun z ↦ ?_, fun g z ↦ SemilinearTensor.lid_smul g z⟩
  · induction z with
    | tmul a x => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
  · induction z with
    | tmul a x => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']

/-- The **right unitor** `x ⊗ a ↦ a • x` is a morphism of `(φ, N, G)`-modules from the tensor
product with the unit module. -/
theorem rid_mem_homSubmodule :
    (SemilinearTensor.rid L D).toLinearMap ∈ (M.tensor (tensorUnit c hσ)).homSubmodule M := by
  refine mem_homSubmodule_iff.2 ⟨fun z ↦ ?_, fun z ↦ ?_, fun g z ↦ SemilinearTensor.rid_smul g z⟩
  · induction z with
    | tmul x a => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
  · induction z with
    | tmul x a => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']

end Tensor

section Coind

/-! ### Coinduction is lax monoidal -/

variable {S : Type*} [SetLike S G] [SubmonoidClass S G] {H : S} {W W' W'' : Type*}
  [AddCommGroup W] [Module L W] [DistribMulAction H W] [SMulDistribClass H L W]
  [AddCommGroup W'] [Module L W'] [DistribMulAction H W'] [SMulDistribClass H L W']
  [AddCommGroup W''] [Module L W''] [DistribMulAction H W''] [SMulDistribClass H L W'']
  [SMulCommClass G F L] [Module F W] [IsScalarTower F L W] [Module F W'] [IsScalarTower F L W']
  [Module F W''] [IsScalarTower F L W'']
  (hσ : ∀ (g : G) (a : L), g • σ a = σ (g • a)) (hc : ∀ g : G, g • c = c)
  (M : PhiNGModule σ c H W) (M' : PhiNGModule σ c H W') (M'' : PhiNGModule σ c H W'')

-- The statement typechecks because the two actions of `H` on `coind M ⊗ coind M'`, by
-- restriction of the diagonal action of `G` and diagonally through the restricted actions, agree
-- up to reducible and instance unfolding. This is checked by an `example` after the diagonal
-- action instances in `TauCeti.LinearAlgebra.TensorProduct.SemilinearTensor`.
omit [Module F W'] [IsScalarTower F L W'] in
/-- The tensor product of the two evaluations at `1` is a morphism from the restriction of
`coind M ⊗ coind M'` to `H` to `M ⊗ M'`: restriction to `H` is compatible with tensor products,
and evaluation at `1` is the counit of coinduction. -/
theorem map_evalOne_mem_homSubmodule :
    SemilinearTensor.map L (evalOne L H W) (evalOne L H W') ∈
      (((M.coind hσ hc).tensor (M'.coind hσ hc)).restrictSubmonoid H).homSubmodule
        (M.tensor M') := by
  refine mem_homSubmodule_iff.2 ⟨fun z ↦ ?_, fun z ↦ ?_, fun h z ↦ ?_⟩
  · induction z with
    | tmul ψ χ => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
  · induction z with
    | tmul ψ χ => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
  · induction z with
    | tmul ψ χ =>
      simp [setLike_smul_def H h, ← SemilinearCoind.map_mul_left]
    | add z z' hz hz' => simp only [smul_add, map_add, hz, hz']

/-- The **lax monoidal structure map** of coinduction, the morphism
`coind M ⊗ coind M' → coind (M ⊗ M')`, `ψ ⊗ χ ↦ (g ↦ ψ g ⊗ χ g)`
(`TauCeti.PhiNGModule.coindTensorHom_apply_tmul_apply`). Under Frobenius reciprocity it
corresponds to the tensor product of the two evaluations at `1`. -/
def coindTensorHom :
    ((M.coind hσ hc).tensor (M'.coind hσ hc)).homSubmodule ((M.tensor M').coind hσ hc) :=
  homSubmoduleRestrictEquivCoind hσ hc (M.tensor M') _ ⟨_, map_evalOne_mem_homSubmodule hσ hc M M'⟩

omit [Module F W'] [IsScalarTower F L W'] in
@[simp]
theorem coindTensorHom_apply_tmul_apply (ψ : SemilinearCoind L H W) (χ : SemilinearCoind L H W')
    (g : G) :
    (coindTensorHom hσ hc M M').val
      (SemilinearTensor.tmul L ψ χ) g = SemilinearTensor.tmul L (ψ g) (χ g) := by
  simp [coindTensorHom, SemilinearCoind.monoid_smul_apply]

omit [SMulCommClass G F L] [Module F W] [IsScalarTower F L W] in
/-- The unit module restricted to `H` is the unit module of `H`. -/
theorem restrictSubmonoid_tensorUnit :
    (tensorUnit c hσ).restrictSubmonoid H = tensorUnit c fun (h : H) a ↦ hσ h a := by
  ext <;> simp

omit [Module F W] [IsScalarTower F L W] in
/-- The **unit map** of the lax monoidal structure of coinduction, the morphism from the unit
module to the coinduced unit module, `a ↦ (g ↦ g • a)`
(`TauCeti.PhiNGModule.coindUnitHom_apply_apply`). Under Frobenius reciprocity it corresponds to
the identity of the unit module of `H`. -/
def coindUnitHom :
    (tensorUnit c hσ).homSubmodule ((tensorUnit c fun (h : H) a ↦ hσ h a).coind hσ hc) :=
  homSubmoduleRestrictEquivCoind hσ hc _ (tensorUnit c hσ)
    ⟨LinearMap.id, restrictSubmonoid_tensorUnit (H := H) hσ ▸ id_mem_homSubmodule _⟩

omit [Module F W] [IsScalarTower F L W] in
@[simp]
theorem coindUnitHom_apply_apply (a : L) (g : G) :
    (coindUnitHom (H := H) hσ hc).val a g = g • a := by
  simp [coindUnitHom]

variable {M M'} in
omit [Module F W'] [IsScalarTower F L W'] in
/-- **Naturality** of the lax monoidal structure map of coinduction. -/
theorem coindTensorHom_naturality {V V' : Type*} [AddCommGroup V] [Module L V]
    [DistribMulAction H V] [SMulDistribClass H L V] [AddCommGroup V'] [Module L V']
    [DistribMulAction H V'] [SMulDistribClass H L V'] [Module F V] [IsScalarTower F L V]
    [Module F V'] [IsScalarTower F L V'] {N : PhiNGModule σ c H V} {N' : PhiNGModule σ c H V'}
    (f : M.homSubmodule N) (f' : M'.homSubmodule N') :
    (coindTensorHom hσ hc N N').val ∘ₗ
        SemilinearTensor.map L (coindHom hσ hc M N f).val
          (coindHom hσ hc M' N' f').val =
      (coindHom hσ hc (M.tensor M') (N.tensor N')
          ⟨_, map_mem_homSubmodule_tensor M M' f.property f'.property⟩).val ∘ₗ
        (coindTensorHom hσ hc M M').val :=
  SemilinearTensor.ext L fun ψ χ ↦ by ext g; simp

/-- The lax monoidal structure map of coinduction is **symmetric**: it commutes with the
symmetries. -/
theorem coindTensorHom_comm :
    (coindTensorHom hσ hc M' M).val ∘ₗ
        (SemilinearTensor.comm L _ _).toLinearMap =
      (coindHom hσ hc (M.tensor M') (M'.tensor M) ⟨_, comm_mem_homSubmodule M M'⟩).val ∘ₗ
        (coindTensorHom hσ hc M M').val :=
  SemilinearTensor.ext L fun ψ χ ↦ by ext g; simp

omit [Module F W''] [IsScalarTower F L W''] in
/-- The lax monoidal structure map of coinduction is **associative**: it commutes with the
associators. -/
theorem coindTensorHom_assoc :
    (coindTensorHom hσ hc M (M'.tensor M'')).val ∘ₗ
        SemilinearTensor.map L LinearMap.id
          (coindTensorHom hσ hc M' M'').val ∘ₗ
        (SemilinearTensor.assoc L _ _ _).toLinearMap =
      (coindHom hσ hc ((M.tensor M').tensor M'') (M.tensor (M'.tensor M''))
          ⟨_, assoc_mem_homSubmodule M M' M''⟩).val ∘ₗ
        (coindTensorHom hσ hc (M.tensor M') M'').val ∘ₗ
        SemilinearTensor.map L
          (coindTensorHom hσ hc M M').val
          LinearMap.id := by
  refine SemilinearTensor.ext L fun u χ ↦ ?_
  induction u with
  | tmul ψ φ => ext g; simp
  | add u u' hu hu' => simp only [SemilinearTensor.add_tmul, map_add, hu, hu']

/-- The lax monoidal structure map of coinduction is **left unital**: composed with the unit map
it is the left unitor. -/
theorem coindTensorHom_lid :
    (coindHom hσ hc ((tensorUnit c fun (h : H) a ↦ hσ h a).tensor M) M
          ⟨_, lid_mem_homSubmodule M fun (h : H) a ↦ hσ h a⟩).val ∘ₗ
        (coindTensorHom hσ hc (tensorUnit c fun (h : H) a ↦ hσ h a) M).val ∘ₗ
        SemilinearTensor.map L (coindUnitHom (H := H) hσ hc).val
          LinearMap.id =
      (SemilinearTensor.lid L _).toLinearMap :=
  SemilinearTensor.ext L fun a ψ ↦ by ext g; simp

/-- The lax monoidal structure map of coinduction is **right unital**: composed with the unit map
it is the right unitor. -/
theorem coindTensorHom_rid :
    (coindHom hσ hc (M.tensor (tensorUnit c fun (h : H) a ↦ hσ h a)) M
          ⟨_, rid_mem_homSubmodule M fun (h : H) a ↦ hσ h a⟩).val ∘ₗ
        (coindTensorHom hσ hc M (tensorUnit c fun (h : H) a ↦ hσ h a)).val ∘ₗ
        SemilinearTensor.map L LinearMap.id
          (coindUnitHom (H := H) hσ hc).val =
      (SemilinearTensor.rid L _).toLinearMap :=
  SemilinearTensor.ext L fun ψ a ↦ by ext g; simp

end Coind

end PhiNGModule

end TauCeti
