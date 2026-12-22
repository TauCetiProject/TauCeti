/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.RepresentationTheory.KLR.Concatenation.Basis

/-!
# The quiver Hecke algebra is a free left module over a concatenation

Let `ι : Rₙ ⊗ Rₘ → Rₙ₊ₘ` be the concatenation map of finite-colour quiver Hecke algebras
(`TauCeti.KLR.QuiverHeckeAlgebra.concat`), and fix a reduced expression `û` of each
`(n, m)`-shuffle `u`. Then `û` read backwards, `ûʳᵉᵛ`, is a reduced expression of `u⁻¹`. This
file proves that `Rₙ₊ₘ` is a free *left* `Rₙ ⊗ Rₘ`-module, acting through `ι`, with basis the
`ψ_(ûʳᵉᵛ)`: every element of `Rₙ₊ₘ` is uniquely a sum `∑_u ι(x_u) ψ_(ûʳᵉᵛ)` with
`x_u ∈ Rₙ ⊗ Rₘ` (`TauCeti.KLR.QuiverHeckeAlgebra.concatShuffleEquiv` and
`TauCeti.KLR.QuiverHeckeAlgebra.existsUnique_sum_concat_mul_psi_eq`). This is the ungraded,
all-content form of Khovanov–Lauda, Proposition 2.16: `e(ν, ν′)R(ν + ν′)` is free as a left
`R(ν) ⊗ R(ν′)`-module on the `e(ν, ν′)ψ_(û⁻¹)`.

It is obtained from the right-module freeness of
`TauCeti.KLR.QuiverHeckeAlgebra.shuffleConcatEquiv` by horizontal reflection `ω`
(`TauCeti.KLR.QuiverHeckeAlgebra.reverseOpEquiv`), which reverses products of crossings and
reflects both factors of a concatenation.

Since `ι` is unital, every `Rₙ₊ₘ`-module restricts along it to an `Rₙ ⊗ Rₘ`-module. As `Rₙ₊ₘ`
is a finite free left `Rₙ ⊗ Rₘ`-module, this restriction sends projective `Rₙ₊ₘ`-modules to
projective `Rₙ ⊗ Rₘ`-modules
(`TauCeti.KLR.QuiverHeckeAlgebra.projective_restrictScalars_concat`) and finitely generated ones
to finitely generated ones (`TauCeti.KLR.QuiverHeckeAlgebra.finite_restrictScalars_concat`).

The coefficient ring is any commutative ring, and the parameters need not be homogeneous.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Proposition 2.16.
* R. Rouquier, *2-Kac–Moody algebras*, Proposition 3.12.
-/

public section

noncomputable section

open scoped TensorProduct

open MulOpposite

namespace TauCeti.KLR

namespace QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n m : ℕ}

/-! ### Horizontal reflection of a tensor product -/

variable (P n m) in
/-- Horizontal reflection `x ⊗ x′ ↦ ω(x) ⊗ ω(x′)` of both tensor factors, as a `k`-linear map. -/
private def tensorReverse :
    QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m →ₗ[k]
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m :=
  TensorProduct.map
    ((opLinearEquiv k).symm.toLinearMap ∘ₗ (reverseOpEquiv P n).toLinearMap)
    ((opLinearEquiv k).symm.toLinearMap ∘ₗ (reverseOpEquiv P m).toLinearMap)

private theorem tensorReverse_tmul (z : QuiverHeckeAlgebra P n) (w : QuiverHeckeAlgebra P m) :
    tensorReverse P n m (z ⊗ₜ[k] w) =
      unop (reverseOpEquiv P n z) ⊗ₜ[k] unop (reverseOpEquiv P m w) := by
  simp [tensorReverse]

private theorem tensorReverse_involutive : Function.Involutive (tensorReverse P n m) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul z w => simp [tensorReverse_tmul]
  | add x x' hx hx' => rw [map_add, map_add, hx, hx']

private theorem unop_reverseOpEquiv_concat
    (x : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    unop (reverseOpEquiv P (n + m) (concat P n m x)) = concat P n m (tensorReverse P n m x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z w => rw [tensorReverse_tmul, unop_reverseOpEquiv_concat_tmul]
  | add x x' hx hx' => rw [map_add, map_add, unop_add, hx, hx', map_add, map_add]

private theorem unop_reverseOpEquiv_involutive :
    Function.Involutive fun z : QuiverHeckeAlgebra P n ↦ unop (reverseOpEquiv P n z) := fun z ↦ by
  simp

/-! ### The left shuffle map -/

open scoped Classical in
variable (P) in
/-- The `k`-linear map `x ↦ ∑_u ι(x_u) ψ_((ω u)ʳᵉᵛ)`, for a choice of words `ω u` of the
`(n, m)`-shuffles `u`, the minimal left coset representatives of `Sₙ × Sₘ` in `Sₙ₊ₘ`. It is
left linear over `Rₙ ⊗ Rₘ` acting through `ι` (`concat_mul_concatShuffleMap`). -/
def concatShuffleMap (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1))) :
    ({u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) →ₗ[k] QuiverHeckeAlgebra P (n + m) :=
  LinearMap.lsum k _ k fun u ↦
    LinearMap.mulRight k ((ω u).map psi).reverse.prod ∘ₗ (concat P n m).toLinearMap

open scoped Classical in
@[simp]
theorem concatShuffleMap_apply (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (x : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    concatShuffleMap P ω x =
      ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        concat P n m (x u) * ((ω u).map psi).reverse.prod := by
  simp [concatShuffleMap]

open scoped Classical in
/-- `concatShuffleMap` sends the family that is `x` at the shuffle `u` and zero elsewhere to
`ι(x) ψ_((ω u)ʳᵉᵛ)`. It is a `simp↓` lemma so that it fires before `concatShuffleMap_apply`
expands the map into a sum. -/
@[simp↓]
theorem concatShuffleMap_single (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u})
    (x : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    concatShuffleMap P ω (Pi.single u x) = concat P n m x * ((ω u).map psi).reverse.prod := by
  rw [concatShuffleMap, LinearMap.lsum_piSingle, LinearMap.comp_apply, LinearMap.mulRight_apply,
    AlgHom.toLinearMap_apply]

/-- `concatShuffleMap` is left linear over `Rₙ ⊗ Rₘ`, acting on `Rₙ₊ₘ` through
concatenation. -/
theorem concat_mul_concatShuffleMap (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (c : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m)
    (x : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    concatShuffleMap P ω (fun u ↦ c * x u) = concat P n m c * concatShuffleMap P ω x := by
  classical
  simp only [concatShuffleMap_apply, map_mul, Finset.mul_sum, mul_assoc]

/-- Horizontal reflection turns the left shuffle map into the right one, applied to the
reflected coordinates. -/
private theorem unop_reverseOpEquiv_concatShuffleMap
    (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (x : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    unop (reverseOpEquiv P (n + m) (concatShuffleMap P ω x)) =
      shuffleConcatMap P ω fun u ↦ tensorReverse P n m (x u) := by
  classical
  simp_rw [concatShuffleMap_apply, shuffleConcatMap_apply, map_sum, Finset.unop_sum, map_mul,
    unop_mul, ← List.map_reverse, unop_reverseOpEquiv_psi_prod, unop_reverseOpEquiv_concat,
    List.map_reverse, List.reverse_reverse]

/-- **The quiver Hecke algebra is free as a left module over a concatenation.** For any choice
of reduced expressions `ω u` of the `(n, m)`-shuffles `u`, the map `x ↦ ∑_u ι(x_u) ψ_((ω u)ʳᵉᵛ)`
is bijective. -/
theorem concatShuffleMap_bijective (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u) :
    Function.Bijective (concatShuffleMap P ω) := by
  -- `concatShuffleMap = ω ∘ shuffleConcatMap ∘ (ω ⊗ ω)`, with both reflections involutive.
  have hT : Function.Involutive fun (x : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep
      (blockParabolicSet n m) u} → QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) u ↦
        tensorReverse P n m (x u) :=
    fun x ↦ funext fun u ↦ tensorReverse_involutive (x u)
  have h : ⇑(concatShuffleMap P ω) = (fun z ↦ unop (reverseOpEquiv P (n + m) z)) ∘
      ⇑(shuffleConcatMap P ω) ∘ fun x u ↦ tensorReverse P n m (x u) := by
    ext x
    rw [Function.comp_apply, Function.comp_apply, ← unop_reverseOpEquiv_concatShuffleMap]
    exact (unop_reverseOpEquiv_involutive _).symm
  rw [h]
  exact unop_reverseOpEquiv_involutive.bijective.comp
    ((shuffleConcatMap_bijective ω hω hprod).comp hT.bijective)

variable (P) in
/-- **The quiver Hecke algebra `Rₙ₊ₘ` is free as a left `Rₙ ⊗ Rₘ`-module on the reversed shuffle
crossings.** For any choice of reduced expressions `ω u` of the `(n, m)`-shuffles `u`, the
`k`-linear equivalence `x ↦ ∑_u ι(x_u) ψ_((ω u)ʳᵉᵛ)` from families indexed by the shuffles. It is
left linear over `Rₙ ⊗ Rₘ` acting through `ι`
(`TauCeti.KLR.QuiverHeckeAlgebra.concatShuffleEquiv_symm_concat_mul`). -/
def concatShuffleEquiv (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u) :
    ({u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) ≃ₗ[k] QuiverHeckeAlgebra P (n + m) :=
  LinearEquiv.ofBijective (concatShuffleMap P ω) (concatShuffleMap_bijective ω hω hprod)

@[simp]
theorem concatShuffleEquiv_apply (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)
    (x : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    concatShuffleEquiv P ω hω hprod x = concatShuffleMap P ω x :=
  LinearEquiv.ofBijective_apply _ _

/-- The coordinates of `ι(c) z` over the reversed shuffle crossings are those of `z` multiplied
on the left by `c`. It is a `simp↓` lemma so that it fires before `concat_tmul` rewrites `ι(c)`
for a pure tensor `c`. -/
@[simp↓]
theorem concatShuffleEquiv_symm_concat_mul
    (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)
    (c : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m)
    (z : QuiverHeckeAlgebra P (n + m)) :
    (concatShuffleEquiv P ω hω hprod).symm (concat P n m c * z) =
      fun u ↦ c * (concatShuffleEquiv P ω hω hprod).symm z u := by
  rw [LinearEquiv.symm_apply_eq, concatShuffleEquiv_apply, concat_mul_concatShuffleMap,
    ← concatShuffleEquiv_apply ω hω hprod, LinearEquiv.apply_symm_apply]

/-- The coordinates of `ι(x) ψ_((ω u)ʳᵉᵛ)` over the reversed shuffle crossings are `x` at `u`
and zero elsewhere. It is a high-priority `simp↓` lemma so that it fires before the more general
`concatShuffleEquiv_symm_concat_mul` and before `concat_tmul` rewrites `ι(x)` for a pure tensor
`x`. -/
@[simp↓ high]
theorem concatShuffleEquiv_symm_concat_mul_psi
    (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)
    (u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u})
    (x : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    (concatShuffleEquiv P ω hω hprod).symm (concat P n m x * ((ω u).map psi).reverse.prod) =
      Pi.single u x := by
  rw [LinearEquiv.symm_apply_eq, concatShuffleEquiv_apply, concatShuffleMap_single]

/-- The coordinates of the reversed shuffle crossing `ψ_((ω u)ʳᵉᵛ)` itself are `1` at `u` and
zero elsewhere. -/
@[simp]
theorem concatShuffleEquiv_symm_psi
    (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)
    (u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}) :
    (concatShuffleEquiv P ω hω hprod).symm ((ω u).map psi).reverse.prod = Pi.single u 1 := by
  simpa only [map_one, one_mul] using concatShuffleEquiv_symm_concat_mul_psi ω hω hprod u 1

open scoped Classical in
/-- **Unique expansion over the reversed shuffle crossings.** For any choice of reduced
expressions `ω u` of the `(n, m)`-shuffles `u`, every element of `Rₙ₊ₘ` is uniquely a sum
`∑_u ι(x_u) ψ_((ω u)ʳᵉᵛ)` with `x_u ∈ Rₙ ⊗ Rₘ`. -/
theorem existsUnique_sum_concat_mul_psi_eq
    (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)
    (z : QuiverHeckeAlgebra P (n + m)) :
    ∃! x : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
        QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m,
      ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        concat P n m (x u) * ((ω u).map psi).reverse.prod = z := by
  simpa only [concatShuffleMap_apply] using
    (concatShuffleMap_bijective (P := P) ω hω hprod).existsUnique z

/-! ### Restriction along concatenation -/

variable (P n m) in
/-- The reversed shuffle crossings of `concatShuffleEquiv` form a basis of `Rₙ₊ₘ` as a left
`Rₙ ⊗ Rₘ`-module. -/
private theorem nonempty_basis_concat :
    letI := (concat P n m).toRingHom.toModule
    Nonempty (Module.Basis
      {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}
      (QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) (QuiverHeckeAlgebra P (n + m))) := by
  let := (concat P n m).toRingHom.toModule
  let W := (permCoxeterSystem (n + m)).reducedWord
  let e := concatShuffleEquiv P W (fun u _ ↦ (permCoxeterSystem (n + m)).isReduced_reducedWord u)
    (fun u _ ↦ (permCoxeterSystem (n + m)).wordProd_reducedWord u)
  let e' : ({u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) ≃ₗ[QuiverHeckeAlgebra P n ⊗[k]
        QuiverHeckeAlgebra P m] QuiverHeckeAlgebra P (n + m) :=
    { e with
      map_smul' := fun c x ↦ by
        rw [RingHom.toModule_smul, RingHom.id_apply]
        exact concat_mul_concatShuffleMap W c x }
  exact ⟨Module.Basis.ofEquivFun e'.symm⟩

variable (P n m) in
/-- **`Rₙ₊ₘ` is a free left `Rₙ ⊗ Rₘ`-module**, acting through concatenation. A basis is given
by the reversed shuffle crossings of `concatShuffleEquiv`. -/
theorem free_concat :
    letI := (concat P n m).toRingHom.toModule
    Module.Free (QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m)
      (QuiverHeckeAlgebra P (n + m)) :=
  letI := (concat P n m).toRingHom.toModule
  Module.Free.of_basis (nonempty_basis_concat P n m).some

variable (P n m) in
/-- `Rₙ₊ₘ` is a finitely generated left `Rₙ ⊗ Rₘ`-module, acting through concatenation: it is
generated by the finitely many reversed shuffle crossings. -/
theorem finite_concat :
    letI := (concat P n m).toRingHom.toModule
    Module.Finite (QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m)
      (QuiverHeckeAlgebra P (n + m)) :=
  letI := (concat P n m).toRingHom.toModule
  Module.Finite.of_basis (nonempty_basis_concat P n m).some

/-- **Restriction along concatenation preserves projectivity.** A projective
`Rₙ₊ₘ`-module is projective over `Rₙ ⊗ Rₘ` acting through `ι`. -/
theorem projective_restrictScalars_concat (M : Type*) [AddCommGroup M]
    [Module (QuiverHeckeAlgebra P (n + m)) M] [Module.Projective (QuiverHeckeAlgebra P (n + m)) M] :
    letI := Module.compHom M (concat P n m).toRingHom
    Module.Projective (QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) M := by
  let := Module.compHom M (concat P n m).toRingHom
  let := (concat P n m).toRingHom.toModule
  have := free_concat P n m
  have : IsScalarTower (QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m)
      (QuiverHeckeAlgebra P (n + m)) (QuiverHeckeAlgebra P (n + m)) :=
    ⟨fun c z w ↦ by simp only [RingHom.toModule_smul, smul_eq_mul, mul_assoc]⟩
  have : IsScalarTower (QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m)
      (QuiverHeckeAlgebra P (n + m)) M := ⟨fun c z x ↦ mul_smul (concat P n m c) z x⟩
  exact Module.Projective.trans _ (QuiverHeckeAlgebra P (n + m)) M

/-- **Restriction along concatenation preserves finite generation.** A finitely generated
`Rₙ₊ₘ`-module is finitely generated over `Rₙ ⊗ Rₘ` acting through `ι`. -/
theorem finite_restrictScalars_concat (M : Type*) [AddCommGroup M]
    [Module (QuiverHeckeAlgebra P (n + m)) M] [Module.Finite (QuiverHeckeAlgebra P (n + m)) M] :
    letI := Module.compHom M (concat P n m).toRingHom
    Module.Finite (QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) M := by
  let := Module.compHom M (concat P n m).toRingHom
  let := (concat P n m).toRingHom.toModule
  have := finite_concat P n m
  have : IsScalarTower (QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m)
      (QuiverHeckeAlgebra P (n + m)) (QuiverHeckeAlgebra P (n + m)) :=
    ⟨fun c z w ↦ by simp only [RingHom.toModule_smul, smul_eq_mul, mul_assoc]⟩
  have : IsScalarTower (QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m)
      (QuiverHeckeAlgebra P (n + m)) M := ⟨fun c z x ↦ mul_smul (concat P n m c) z x⟩
  exact Module.Finite.trans (QuiverHeckeAlgebra P (n + m)) M

end QuiverHeckeAlgebra

end TauCeti.KLR
