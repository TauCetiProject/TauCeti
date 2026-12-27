/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symplectic.Basic
public import TauCeti.LinearAlgebra.TensorProduct.SemilinearTensor
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import TauCeti.LinearAlgebra.BilinearMap.BaseChange
import TauCeti.LinearAlgebra.PerfectPairing.BaseChange

/-!
# Extension of scalars of symplectic pairs and the fibres `V_ψ`

Let `(V, L, ω)` be a `G`-equivariant symplectic `A`-module and `B` a commutative `A`-algebra on
which `G` acts by ring endomorphisms compatibly with its action on `A`
(`SMulDistribClass G A B`, which says that `algebraMap A B` is `G`-equivariant). Then
`(B ⊗[A] V, B ⊗[A] L, ω_B)`, with

```text
ω_B (b ⊗ x, b' ⊗ y) = (b * b') ⊗ ω (x, y)
```

and the diagonal action `g • (b ⊗ x) = (g • b) ⊗ (g • x)`, is a `G`-equivariant symplectic
`B`-module: `B ⊗[A] V` is finite projective, `B ⊗[A] L` is free of rank one, `ω_B` is alternating
and `G`-equivariant, and it is perfect because the dual of a finite projective module commutes
with base change. The maps `x ↦ 1 ⊗ x` form a morphism of symplectic pairs
`(A, V) → (B, B ⊗[A] V)`, and every morphism of symplectic pairs out of `(B, B ⊗[A] V)` is
determined by its algebra component and its composite with this one.

The main instance is the *fibre* of a symplectic pair at a point. Let `A` be a finite-dimensional
commutative `ℚ_p`-algebra with a continuous action of a profinite group `G`, and let
`ψ : A →ₐ[ℚ_p] ℚ_p` be a point of `Σ_A`, with stabiliser `G_ψ = {g | ψ (g • a) = ψ a for all a}`.
Make `ℚ_p` an `A`-algebra through `ψ` and let `G_ψ` act trivially on it; the compatibility
`SMulDistribClass G_ψ A ℚ_p` is then exactly the definition of `G_ψ`. Extending scalars along
`ψ` the restriction of `(A, V)` to `G_ψ` gives the fibre `V_ψ = ℚ_p ⊗_{A,ψ} V`, a symplectic
representation of `G_ψ` with similitude line `L_ψ = ℚ_p ⊗_{A,ψ} L`. When `A` is split these
fibres are the factors into which `V` decomposes.

The underlying modules are `TauCeti.SemilinearTensor A B V` and `TauCeti.SemilinearTensor A B L`,
type synonyms of `B ⊗[A] V` and `B ⊗[A] L` carrying the diagonal action of `G`. Mathlib's own
action of `G` on `B ⊗[A] V` acts on the left factor only and would form a diamond with it when
`G` acts trivially on `A`.

## Main definitions

* `TauCeti.EquivariantSymplecticModule.baseChange`: the extension of scalars of a `G`-equivariant
  symplectic `A`-module along a `G`-equivariant `A`-algebra `B`.
* `TauCeti.EquivariantSymplecticModule.toBaseChange`: the morphism of symplectic pairs
  `(A, V) → (B, B ⊗[A] V)` given by `x ↦ 1 ⊗ x`.
* `TauCeti.EquivariantSymplecticModule.liftBaseChange`: the morphism `(B, B ⊗[A] V) → (A', V')`,
  `b ⊗ x ↦ g b • f x`, induced by a morphism `f : (A, V) → (A', V')` and an equivariant algebra
  map `g : B → A'` extending the algebra component of `f`.

## Main results

* `TauCeti.EquivariantSymplecticModule.baseChange_form_tmul_tmul`:
  `ω_B (b ⊗ x, b' ⊗ y) = (b * b') ⊗ ω (x, y)`.
* `TauCeti.EquivariantSymplecticModule.baseChange_form_apply`: the pairing of the extension is
  Mathlib's base change `LinearMap.BilinMap.baseChange` of `ω`.
* `TauCeti.EquivariantSymplecticModule.liftBaseChange_comp_toBaseChange`,
  `TauCeti.EquivariantSymplecticModule.Hom.ext_baseChange` and
  `TauCeti.EquivariantSymplecticModule.Hom.eq_liftBaseChange`: the universal property of extension
  of scalars. Composing `liftBaseChange f g` with `toBaseChange` gives back `f`, and a morphism out
  of `(B, B ⊗[A] V)` is determined by its algebra component and its composite with
  `toBaseChange`.

## References

* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, Annals of Mathematics
  201 (2025); arXiv:2204.13674v1, Definition 4.3 and the fibres `V_ψ` of §6.1.
-/

public section

namespace TauCeti

namespace EquivariantSymplecticModule

open SemilinearTensor (leftEquiv tmul)

variable {G A V L : Type*} [Monoid G] [CommRing A] [MulSemiringAction G A]
  [AddCommGroup V] [Module A V] [DistribMulAction G V] [SMulDistribClass G A V]
  [AddCommGroup L] [Module A L] [DistribMulAction G L] [SMulDistribClass G A L]
  (M : EquivariantSymplecticModule G A V L)
  (B : Type*) [CommRing B] [Algebra A B] [MulSemiringAction G B] [SMulDistribClass G A B]

section BaseChange

/-- The **extension of scalars** of a `G`-equivariant symplectic `A`-module `(V, L, ω)` along a
commutative `A`-algebra `B` with a compatible action of `G`: the module `B ⊗[A] V` with
similitude line `B ⊗[A] L`, the pairing `ω_B (b ⊗ x, b' ⊗ y) = (b * b') ⊗ ω (x, y)` and the
diagonal action of `G`. For `B = ℚ_p`, made an `A`-algebra by a point `ψ` of `A`, and `G` the
stabiliser of `ψ` acting trivially on `ℚ_p`, it is the fibre `V_ψ = ℚ_p ⊗_{A,ψ} V`. -/
noncomputable def baseChange :
    EquivariantSymplecticModule G B (SemilinearTensor A B V) (SemilinearTensor A B L) where
  form := ((LinearMap.BilinMap.baseChange B M.form).compl₁₂ (leftEquiv A B V B).toLinearMap
    (leftEquiv A B V B).toLinearMap).compr₂ (leftEquiv A B L B).symm.toLinearMap
  isAlt z := by
    simpa using M.isAlt.baseChange B (leftEquiv A B V B z)
  form_bijective := by
    have := M.finite
    have := M.projective
    -- The pairing is Mathlib's base change of `ω`, conjugated by the identifications
    -- `leftEquiv` of the semilinear tensor products with the ordinary ones.
    have hbc := LinearMap.BilinMap.bijective_baseChange B M.nonempty_linearEquiv_self
      M.form_bijective
    convert (LinearEquiv.arrowCongr (leftEquiv A B V B).symm
      (leftEquiv A B L B).symm).bijective.comp (hbc.comp (leftEquiv A B V B).bijective) using 1
    ext z w
    simp
  smul_form g z w := by
    induction z using SemilinearTensor.induction_on with
    | tmul a x =>
      induction w using SemilinearTensor.induction_on with
      | tmul b y => simp [M.smul_form]
      | add w w' hw hw' => simp only [map_add, smul_add, hw, hw']
    | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, smul_add, hz, hz']
  finite := have := M.finite; Module.Finite.equiv (leftEquiv A B V B).symm
  projective := have := M.projective; Module.Projective.of_equiv (leftEquiv A B V B).symm
  nonempty_linearEquiv_self := by
    obtain ⟨e⟩ := M.nonempty_linearEquiv_self
    exact ⟨(leftEquiv A B L B).trans <| (LinearEquiv.baseChange A B L A e).trans
      (TensorProduct.AlgebraTensorModule.rid A B B)⟩

/-- The pairing of the extension of scalars on pure tensors:
`ω_B (b ⊗ x, b' ⊗ y) = (b * b') ⊗ ω (x, y)`. -/
@[simp]
theorem baseChange_form_tmul_tmul (b b' : B) (x y : V) :
    (M.baseChange B).form (tmul A b x) (tmul A b' y) = tmul A (b * b') (M.form x y) := by
  simp [baseChange]

/-- The pairing of the extension of scalars is Mathlib's base change of `ω`, through the
identifications of the semilinear tensor products with the ordinary ones. -/
theorem baseChange_form_apply (z w : SemilinearTensor A B V) :
    leftEquiv A B L B ((M.baseChange B).form z w) =
      LinearMap.BilinMap.baseChange B M.form (leftEquiv A B V B z) (leftEquiv A B V B w) := by
  simp [baseChange]

end BaseChange

section ToBaseChange

variable (k : Type*) [CommSemiring k] [Algebra k A] [Algebra k B] [IsScalarTower k A B]

/-- The pure tensors `x ↦ 1 ⊗ x` of an extension of scalars, as a semilinear map along any ring
homomorphism `σ` equal to `algebraMap A B`, such as the structure map of an algebra over `k`. -/
private noncomputable def oneTmul (D : Type*) [AddCommGroup D] [Module A D] (σ : A →+* B)
    (hσ : ∀ a, σ a = algebraMap A B a) : D →ₛₗ[σ] SemilinearTensor A B D where
  toFun x := tmul A 1 x
  map_add' := SemilinearTensor.tmul_add A 1
  map_smul' a x := by
    rw [SemilinearTensor.tmul_smul, ← SemilinearTensor.smul_tmul_left, SemilinearTensor.smul_tmul',
      hσ, Algebra.smul_def, smul_eq_mul, mul_one]

@[simp]
private theorem oneTmul_apply (D : Type*) [AddCommGroup D] [Module A D] (σ : A →+* B)
    (hσ : ∀ a, σ a = algebraMap A B a) (x : D) : oneTmul B D σ hσ x = tmul A 1 x :=
  (rfl)

/-- The **canonical morphism** of symplectic pairs `(A, V) → (B, B ⊗[A] V)` into an extension of
scalars, over a common base `k`: the structure map `A → B` on algebras, and `x ↦ 1 ⊗ x` on
modules and on similitude lines. -/
noncomputable def toBaseChange : Hom k M (M.baseChange B) where
  algHom := IsScalarTower.toAlgHom k A B
  algHom_smul g a := by simpa using algebraMap.smul' g a B
  moduleHom := oneTmul B V _ (congrFun (IsScalarTower.coe_toAlgHom' k A B))
  lineHom := oneTmul B L _ (congrFun (IsScalarTower.coe_toAlgHom' k A B))
  moduleHom_smul g x := by simp
  lineHom_smul g l := by simp
  lineHom_form x y := by simp

@[simp]
theorem toBaseChange_algHom : (M.toBaseChange B k).algHom = IsScalarTower.toAlgHom k A B :=
  (rfl)

@[simp]
theorem toBaseChange_moduleHom_apply (x : V) : (M.toBaseChange B k).moduleHom x = tmul A 1 x :=
  (rfl)

@[simp]
theorem toBaseChange_lineHom_apply (l : L) : (M.toBaseChange B k).lineHom l = tmul A 1 l :=
  (rfl)

end ToBaseChange

section Lift

variable {k : Type*} [CommSemiring k] [Algebra k A] [Algebra k B]
  {A' V' L' : Type*} [CommRing A'] [MulSemiringAction G A'] [Algebra k A']
  [AddCommGroup V'] [Module A' V'] [DistribMulAction G V'] [SMulDistribClass G A' V']
  [AddCommGroup L'] [Module A' L'] [DistribMulAction G L'] [SMulDistribClass G A' L']
  {M' : EquivariantSymplecticModule G A' V' L'}

variable {M B}

/-- The extension `b ⊗ x ↦ g b • φ x` of a semilinear map `φ : D → D'` along a ring homomorphism
`g : B → A'` that restricts to the underlying ring homomorphism `σ` of `φ` on `A`. -/
private noncomputable def liftTmul {D D' : Type*} [AddCommGroup D] [Module A D] [AddCommGroup D']
    [Module A' D'] {σ : A →+* A'} (g : B →+* A') (φ : D →ₛₗ[σ] D')
    (hg : g.comp (algebraMap A B) = σ) : SemilinearTensor A B D →ₛₗ[g] D' where
  toFun z := TensorProduct.liftAddHom
    { toFun b :=
        { toFun x := g b • φ x
          map_zero' := by rw [map_zero, smul_zero]
          map_add' x x' := by rw [map_add, smul_add] }
      map_zero' := by ext x; simp
      map_add' b b' := by ext x; simp [add_smul] }
    (fun a b x ↦ by simp [Algebra.smul_def, ← hg, mul_smul, mul_comm (g (algebraMap A B a))])
    (leftEquiv A B D B z)
  map_add' z z' := by rw [map_add, map_add]
  map_smul' b z := by
    induction z using SemilinearTensor.induction_on with
    | tmul b' x => simp [SemilinearTensor.smul_tmul', mul_smul]
    | add z z' hz hz' => simp only [smul_add, map_add] at hz hz' ⊢; rw [hz, hz']

@[simp]
private theorem liftTmul_tmul {D D' : Type*} [AddCommGroup D] [Module A D] [AddCommGroup D']
    [Module A' D'] {σ : A →+* A'} (g : B →+* A') (φ : D →ₛₗ[σ] D')
    (hg : g.comp (algebraMap A B) = σ) (b : B) (x : D) :
    liftTmul g φ hg (tmul A b x) = g b • φ x := by
  simp [liftTmul]

/-- The **universal property of extension of scalars**: a morphism of symplectic pairs
`f : (A, V) → (A', V')` together with a `G`-equivariant `k`-algebra map `g : B → A'` extending
the algebra component of `f` induces the morphism `(B, B ⊗[A] V) → (A', V')` given by
`b ⊗ x ↦ g b • f x` on modules and on similitude lines. -/
noncomputable def liftBaseChange (f : Hom k M M') (g : B →ₐ[k] A')
    (hg : ∀ a, g (algebraMap A B a) = f.algHom a) (hgG : ∀ (h : G) (b : B), g (h • b) = h • g b) :
    Hom k (M.baseChange B) M' where
  algHom := g
  algHom_smul := hgG
  moduleHom := liftTmul (g : B →+* A') f.moduleHom (RingHom.ext hg)
  lineHom := liftTmul (g : B →+* A') f.lineHom (RingHom.ext hg)
  moduleHom_smul h z := by
    induction z using SemilinearTensor.induction_on with
    | tmul b x => simp [hgG, f.moduleHom_smul, smul_distrib_smul]
    | add z z' hz hz' => simp only [smul_add, map_add, hz, hz']
  lineHom_smul h z := by
    induction z using SemilinearTensor.induction_on with
    | tmul b l => simp [hgG, f.lineHom_smul, smul_distrib_smul]
    | add z z' hz hz' => simp only [smul_add, map_add, hz, hz']
  lineHom_form z w := by
    induction z using SemilinearTensor.induction_on with
    | tmul b x =>
      induction w using SemilinearTensor.induction_on with
      | tmul b' y => simp [f.lineHom_form, mul_smul, smul_comm (g b)]
      | add w w' hw hw' => simp only [map_add, hw, hw']
    | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']

variable (f : Hom k M M') (g : B →ₐ[k] A') (hg : ∀ a, g (algebraMap A B a) = f.algHom a)
  (hgG : ∀ (h : G) (b : B), g (h • b) = h • g b)

@[simp]
theorem liftBaseChange_algHom : (liftBaseChange f g hg hgG).algHom = g :=
  (rfl)

@[simp]
theorem liftBaseChange_moduleHom_tmul (b : B) (x : V) :
    (liftBaseChange f g hg hgG).moduleHom (tmul A b x) = g b • f.moduleHom x :=
  liftTmul_tmul (g : B →+* A') f.moduleHom (RingHom.ext hg) b x

@[simp]
theorem liftBaseChange_lineHom_tmul (b : B) (l : L) :
    (liftBaseChange f g hg hgG).lineHom (tmul A b l) = g b • f.lineHom l :=
  liftTmul_tmul (g : B →+* A') f.lineHom (RingHom.ext hg) b l

variable [IsScalarTower k A B]

/-- The morphism induced on the extension of scalars restricts to the original morphism. -/
@[simp]
theorem liftBaseChange_comp_toBaseChange :
    (liftBaseChange f g hg hgG).comp (M.toBaseChange B k) = f := by
  ext <;> simp [hg]

/-- **Uniqueness in the universal property of extension of scalars**: two morphisms of
symplectic pairs out of `(B, B ⊗[A] V)` with the same algebra component are equal if their
composites with `toBaseChange` are. -/
theorem Hom.ext_baseChange {f f' : Hom k (M.baseChange B) M'} (hA : f.algHom = f'.algHom)
    (h : f.comp (M.toBaseChange B k) = f'.comp (M.toBaseChange B k)) : f = f' := by
  have hV (x : V) : f.moduleHom (tmul A 1 x) = f'.moduleHom (tmul A 1 x) := by
    simpa using congr(($h).moduleHom x)
  have hL (l : L) : f.lineHom (tmul A 1 l) = f'.lineHom (tmul A 1 l) := by
    simpa using congr(($h).lineHom l)
  refine Hom.ext hA (fun z ↦ ?_) (fun z ↦ ?_)
  · induction z using SemilinearTensor.induction_on with
    | tmul b x =>
      rw [← mul_one b, ← smul_eq_mul, ← SemilinearTensor.smul_tmul', LinearMap.map_smulₛₗ,
        LinearMap.map_smulₛₗ, hV, hA]
    | add z z' hz hz' => rw [map_add, map_add, hz, hz']
  · induction z using SemilinearTensor.induction_on with
    | tmul b l =>
      rw [← mul_one b, ← smul_eq_mul, ← SemilinearTensor.smul_tmul', LinearMap.map_smulₛₗ,
        LinearMap.map_smulₛₗ, hL, hA]
    | add z z' hz hz' => rw [map_add, map_add, hz, hz']

/-- A morphism of symplectic pairs out of `(B, B ⊗[A] V)` is the morphism induced by its
composite with `toBaseChange` and its algebra component. -/
theorem Hom.eq_liftBaseChange (f : Hom k (M.baseChange B) M') :
    f = liftBaseChange (f.comp (M.toBaseChange B k)) f.algHom (fun a ↦ by simp)
      f.algHom_smul :=
  Hom.ext_baseChange rfl (by rw [liftBaseChange_comp_toBaseChange])

end Lift

end EquivariantSymplecticModule

end TauCeti
