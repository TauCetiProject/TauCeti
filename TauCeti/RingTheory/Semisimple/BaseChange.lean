/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Central.Defs
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
-- Non-public: used only inside proofs. The Wedderburn–Artin presentation, the matrix and product
-- comparisons for tensor products, the simplicity of a tensor product with a central simple
-- algebra, the reducedness of a separable base change and the canonical action of
-- `L ⊗[k] B` on `L ⊗[k] M` are the steps of the arguments below.
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.TensorProduct.Pi
import TauCeti.Algebra.CentralSimple.TensorProduct
import TauCeti.Algebra.Subalgebra.Center.Basic
import TauCeti.Algebra.TensorProduct.Module
import TauCeti.RingTheory.SimpleModule.Basic
import TauCeti.RingTheory.SimpleModule.Subalgebra
import TauCeti.RingTheory.Unramified.Field

/-!
# Semisimplicity is preserved by base change when the centre is separable

Let `k` be a field and `L / k` any field extension. A finite-dimensional semisimple `k`-algebra `B`
whose centre is a separable `k`-algebra has semisimple base change `L ⊗[k] B`. Over a perfect field
this holds for every finite-dimensional semisimple `B`, and a finite-dimensional semisimple module
`M` over a `k`-algebra `A` has semisimple base change `L ⊗[k] M` over `L ⊗[k] A`.

The proof for algebras follows the structure of `B`. By Wedderburn–Artin, `B` is a finite product
of matrix algebras `Mₙ(D)` over division algebras `D` finite-dimensional over `k`, and base change
commutes with finite products and matrix algebras, so it suffices to treat `L ⊗[k] D`. The centre
`Z` of `D` is a finite field extension of `k`, and `D` is central simple over `Z`. It is separable
over `k` when `k` is perfect, and also when the centre of `B` is separable: an element `z` of `Z`,
as a scalar matrix in its own factor and `0` in the others, is central in `B`, and its minimal
polynomial over `k` annihilates `z`. Then `L ⊗[k] D = D ⊗[Z] (Z ⊗[k] L)`, and `Z ⊗[k] L`
is a reduced Artinian ring (a separable base change is reduced), hence a finite product of fields
`F`. Each `D ⊗[Z] F` is simple, as the tensor product of a central simple algebra with a simple
one, and Artinian, so `L ⊗[k] D` is a finite product of simple Artinian rings.

For modules, the action of `A` on `M` factors through its image `B` in `End_k(M)`, a
finite-dimensional semisimple algebra (`Subalgebra.isSemisimpleRing_of_isSemisimpleModule`, in
`TauCeti.RingTheory.SimpleModule.Subalgebra`), and the action of
`L ⊗[k] A` on `L ⊗[k] M` factors through the semisimple ring `L ⊗[k] B`.

Separability of the centre is essential. For `k = 𝔽_p(s)` and `B = k(s^{1/p})`, the field `B` is
semisimple, but `B ⊗[k] B` contains the nonzero nilpotent `s^{1/p} ⊗ 1 - 1 ⊗ s^{1/p}`, so it is
not semisimple. Finite-dimensionality is essential too: for `B = k(t)`, the ring `k(t) ⊗[k] k(t)`
is a domain that is not a field, so it is not semisimple.

## Main results

* `TauCeti.isSemisimpleRing_tensorProduct_of_isSeparable_center`: **base change of a
  finite-dimensional semisimple algebra with separable centre is semisimple** (an instance).
* `TauCeti.isSemisimpleRing_tensorProduct_of_perfectField`: **base change of a finite-dimensional
  semisimple algebra over a perfect field is semisimple** (an instance).
* `TauCeti.isSemisimpleModule_tensorProduct_of_perfectField`: **base change of a
  finite-dimensional semisimple module over a perfect field is semisimple**, over the base change
  of the algebra.
* `TauCeti.isSemisimpleRing_tensorProduct_of_isCentral`: `D ⊗[Z] R` is semisimple for `D` finite
  central simple over a field `Z` and `R` a reduced commutative Artinian `Z`-algebra.

## References

* Stacks Project, tag 030U (separable base change is reduced; here the instance
  `TauCeti.Algebra.FormallyUnramified.isReduced_tensorProduct_field`) and tag 074H (base
  change of a central simple algebra).
* N. Bourbaki, *Algebra, Chapter 8*, §12, no. 7, for the behaviour of semisimplicity under
  extension of scalars.
-/

public section

open scoped TensorProduct

namespace TauCeti


/-! ### Base change of a central simple algebra to a reduced Artinian ring -/

/-- **A central simple algebra tensored with a reduced Artinian ring is semisimple.** For `D`
finite-dimensional central simple over a field `Z` and `R` a reduced commutative Artinian
`Z`-algebra, `R` is a finite product of fields `F`, so `D ⊗[Z] R` is the product of the simple
Artinian rings `D ⊗[Z] F`. -/
theorem isSemisimpleRing_tensorProduct_of_isCentral {Z D R : Type*} [Field Z] [Ring D]
    [Algebra Z D] [Algebra.IsCentral Z D] [IsSimpleRing D] [FiniteDimensional Z D] [CommRing R]
    [Algebra Z R] [IsArtinianRing R] [IsReduced R] : IsSemisimpleRing (D ⊗[Z] R) := by
  classical
  have : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  have (m : MaximalSpectrum R) : IsSemisimpleRing (D ⊗[Z] (R ⧸ m.asIdeal)) := by
    let : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field _
    have : IsArtinianRing (D ⊗[Z] (R ⧸ m.asIdeal)) :=
      have : IsArtinianRing ((R ⧸ m.asIdeal) ⊗[Z] D) := .of_finite (R ⧸ m.asIdeal) _
      (Algebra.TensorProduct.comm Z (R ⧸ m.asIdeal) D).toRingEquiv.isArtinianRing
    infer_instance
  exact ((Algebra.TensorProduct.congr AlgEquiv.refl
    ((IsArtinianRing.equivPi R).restrictScalars Z)).trans
      (Algebra.TensorProduct.piRight Z Z D _)).symm.toRingEquiv.isSemisimpleRing

/-! ### Base change when the centre is separable -/

section SeparableCenter

variable {k : Type*} [Field k] (L : Type*) [Field L] [Algebra k L]

/-- The base change of a finite-dimensional division algebra with separable centre is semisimple:
it is `D ⊗[Z] (Z ⊗[k] L)` for the centre `Z` of `D`, and `Z ⊗[k] L` is reduced since `Z / k` is
separable. -/
private theorem isSemisimpleRing_tensorProduct_divisionRing (D : Type*) [DivisionRing D]
    [Algebra k D] [FiniteDimensional k D] [Algebra.IsSeparable k (Subalgebra.center k D)] :
    IsSemisimpleRing (L ⊗[k] D) := by
  have : FiniteDimensional (Subalgebra.center k D) D := Subalgebra.finite_centerAlgebra_of_finite
  -- `of_isSeparable` reads the separability instance through the field structure of the centre,
  -- which agrees with its subalgebra structure only up to unfolding, so it is passed explicitly.
  have : Algebra.FormallyUnramified k (Subalgebra.center k D) :=
    @Algebra.FormallyUnramified.of_isSeparable k (Subalgebra.center k D) _ _ _ ‹_›
  have := isSemisimpleRing_tensorProduct_of_isCentral (Z := Subalgebra.center k D) (D := D)
    (R := Subalgebra.center k D ⊗[k] L)
  have : IsSemisimpleRing (D ⊗[k] L) :=
    ((Algebra.TensorProduct.assoc k (Subalgebra.center k D) (Subalgebra.center k D) D
      (Subalgebra.center k D) L).symm.toRingEquiv.trans
      (Algebra.TensorProduct.congr (Algebra.TensorProduct.rid (Subalgebra.center k D)
        (Subalgebra.center k D) D)
        AlgEquiv.refl).toRingEquiv).isSemisimpleRing
  exact (Algebra.TensorProduct.comm k D L).toRingEquiv.isSemisimpleRing

variable {n : ℕ} {D : Fin n → Type*} {d : Fin n → ℕ} [∀ i, DivisionRing (D i)]
  [∀ i, Algebra k (D i)]

/-- A finite product of matrix algebras over finite-dimensional division algebras with separable
centres has semisimple base change: base change commutes with finite products and with matrix
algebras, and each `L ⊗[k] D i` is semisimple. -/
private theorem isSemisimpleRing_tensorProduct_of_algEquiv_pi_matrix {B : Type*} [Ring B]
    [Algebra k B] [∀ i, FiniteDimensional k (D i)]
    [∀ i, Algebra.IsSeparable k (Subalgebra.center k (D i))]
    (e : B ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) : IsSemisimpleRing (L ⊗[k] B) := by
  have (i : Fin n) : IsSemisimpleRing (L ⊗[k] Matrix (Fin (d i)) (Fin (d i)) (D i)) := by
    have := isSemisimpleRing_tensorProduct_divisionRing (k := k) L (D i)
    exact ((Algebra.TensorProduct.congr AlgEquiv.refl (matrixEquivTensor (Fin (d i)) k (D i))).trans
      ((Algebra.TensorProduct.assoc k k k L (D i) (Matrix (Fin (d i)) (Fin (d i)) k)).symm.trans
        (matrixEquivTensor (Fin (d i)) k (L ⊗[k] D i)).symm)).symm.toRingEquiv.isSemisimpleRing
  exact ((Algebra.TensorProduct.congr AlgEquiv.refl e).trans
    (Algebra.TensorProduct.piRight k k L _)).symm.toRingEquiv.isSemisimpleRing

/-- If `B` is a product of nonzero matrix algebras over division algebras `D i` and the centre of
`B` is separable over `k`, then so is the centre of each `D i`. A central element `z` of `D i`
gives the central element of `B` that is the scalar matrix `z` in the `i`-th factor and `0` in the
others, and its minimal polynomial over `k` is annihilated by `z`. -/
private theorem isSeparable_center_of_algEquiv_pi_matrix {B : Type*} [Ring B] [Algebra k B]
    [Algebra.IsSeparable k (Subalgebra.center k B)] [∀ i, NeZero (d i)]
    (e : B ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) (i : Fin n) :
    Algebra.IsSeparable k (Subalgebra.center k (D i)) := by
  classical
  refine Subalgebra.isSeparable_iff.mpr fun z hz ↦ ?_
  let x : Π j, Matrix (Fin (d j)) (Fin (d j)) (D j) := Pi.single i (Matrix.scalar _ z)
  have hx : x ∈ Set.center (Π j, Matrix (Fin (d j)) (Fin (d j)) (D j)) := by
    rw [Set.center_pi, Set.mem_univ_pi]
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simp only [x, Pi.single_eq_same]
      rw [Matrix.center_eq_scalar_image]
      exact ⟨z, Semigroup.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp hz), rfl⟩
    · simp only [x, Pi.single_eq_of_ne hj]
      exact Set.zero_mem_center
  have hsep : IsSeparable k x := e.symm.isSeparable_iff.mp <| Subalgebra.isSeparable_iff.mp ‹_› _ <|
    Subalgebra.mem_center_iff.mpr <| Semigroup.mem_center_iff.mp <|
      (MulEquivClass.apply_mem_center_iff e.symm).mpr hx
  -- Projecting to the `i`-th factor keeps separability, since `minpoly k x` annihilates `x i`.
  have hsep_i : IsSeparable k (Matrix.scalarAlgHom (Fin (d i)) k z) := by
    have hxi : Pi.evalAlgHom k _ i x = Matrix.scalarAlgHom (Fin (d i)) k z := by simp [x]
    rw [← hxi]
    exact hsep.of_dvd (minpoly.dvd k _ (by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]))
  exact (isSeparable_map_iff _ fun _ _ h ↦ Matrix.scalar_inj.mp h).mp hsep_i

/-- **Base change of a finite-dimensional semisimple algebra with separable centre is
semisimple.** For a field `k`, a finite-dimensional semisimple `k`-algebra `B` whose centre is a
separable `k`-algebra and any field extension `L / k`, the ring `L ⊗[k] B` is semisimple.

The separability hypothesis is needed: see the module docstring. Over a perfect field the
conclusion holds for every finite-dimensional semisimple algebra
(`TauCeti.isSemisimpleRing_tensorProduct_of_perfectField`). -/
instance isSemisimpleRing_tensorProduct_of_isSeparable_center (B : Type*) [Ring B] [Algebra k B]
    [FiniteDimensional k B] [IsSemisimpleRing B] [Algebra.IsSeparable k (Subalgebra.center k B)] :
    IsSemisimpleRing (L ⊗[k] B) := by
  obtain ⟨n, D, d, _, _, _, _, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite k B
  have := isSeparable_center_of_algEquiv_pi_matrix e
  exact isSemisimpleRing_tensorProduct_of_algEquiv_pi_matrix L e

end SeparableCenter

/-! ### Base change over a perfect field -/

section PerfectField

variable {k : Type*} [Field k] [PerfectField k] (L : Type*) [Field L] [Algebra k L]

/-- **Base change of a finite-dimensional semisimple algebra over a perfect field is
semisimple.** For a perfect field `k`, a finite-dimensional semisimple `k`-algebra `B` and any
field extension `L / k`, the ring `L ⊗[k] B` is semisimple. The centre of every division algebra
in the Wedderburn decomposition of `B` is a finite extension of `k`, hence separable.

Both hypotheses on `B` and `k` are needed: see the module docstring. In characteristic zero every
field is perfect, so this applies to every field extension of characteristic zero. -/
instance isSemisimpleRing_tensorProduct_of_perfectField (B : Type*) [Ring B] [Algebra k B]
    [FiniteDimensional k B] [IsSemisimpleRing B] : IsSemisimpleRing (L ⊗[k] B) := by
  obtain ⟨n, D, d, _, _, _, -, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite k B
  have (i : Fin n) : Algebra.IsSeparable k (Subalgebra.center k (D i)) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact isSemisimpleRing_tensorProduct_of_algEquiv_pi_matrix L e

variable {A M : Type*} [Ring A] [Algebra k A] [AddCommGroup M] [Module k M] [Module A M]
  [IsScalarTower k A M]

/-- **Base change of a finite-dimensional semisimple module over a perfect field is semisimple.**
Let `k` be a perfect field, `A` a `k`-algebra and `M` an `A`-module that is semisimple and
finite-dimensional over `k`. For every field extension `L / k`, the base change `L ⊗[k] M` is a
semisimple module over `L ⊗[k] A`, for any action of `L ⊗[k] A` on `L ⊗[k] M` given on pure
tensors by `(l ⊗ a) • (l' ⊗ m) = (l * l') ⊗ (a • m)`, such as the one obtained from
`TauCeti.BialgebraModule.tensorPairAction` by `Module.compHom`.

The action of `A` factors through its image `B` in `End_k(M)`, which is a finite-dimensional
semisimple algebra, so the action of `L ⊗[k] A` factors through the semisimple ring
`L ⊗[k] B`. -/
theorem isSemisimpleModule_tensorProduct_of_perfectField [FiniteDimensional k M]
    [IsSemisimpleModule A M] [Module (L ⊗[k] A) (L ⊗[k] M)]
    (h : ∀ (l l' : L) (a : A) (m : M), (l ⊗ₜ[k] a) • (l' ⊗ₜ[k] m) = (l * l') ⊗ₜ[k] (a • m)) :
    IsSemisimpleModule (L ⊗[k] A) (L ⊗[k] M) := by
  have : IsSemisimpleModule (Algebra.lsmul k (A := A) k M).range M :=
    (RingHom.isSemisimpleModule_iff_of_surjective (M := M)
      (Algebra.lsmul k (A := A) k M).rangeRestrict.toRingHom
      (AlgHom.rangeRestrict_surjective _) fun _ _ ↦ rfl).mp ‹_›
  have := (Algebra.lsmul k (A := A) k M).range.isSemisimpleRing_of_isSemisimpleModule
  let : Module (L ⊗[k] (Algebra.lsmul k (A := A) k M).range) (L ⊗[k] M) :=
    Module.compHom _ (BialgebraModule.tensorPairAction k L M).toRingHom
  let φ := (Algebra.TensorProduct.map (AlgHom.id k L)
    (Algebra.lsmul k (A := A) k M).rangeRestrict).toRingHom
  refine (RingHom.isSemisimpleModule_iff_of_surjective (M := L ⊗[k] M) φ
    (Algebra.TensorProduct.map_surjective _ _ Function.surjective_id
      (AlgHom.rangeRestrict_surjective _)) fun t x ↦ ?_).mpr inferInstance
  -- Both actions are pulled back along ring maps (`Module.compHom`), so `•` unfolds to them.
  change φ t • x = t • x
  symm
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp only [map_add, add_smul, ht, hu]
  | tmul l a =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [smul_add, hx, hy]
    | tmul l' m =>
      -- The action of `L ⊗[k] range` on `L ⊗[k] M` is `tensorPairAction` through `Module.compHom`.
      change _ = BialgebraModule.tensorPairAction k L M (Algebra.TensorProduct.map _ _ (l ⊗ₜ a))
        (l' ⊗ₜ m)
      simp [h, Subalgebra.smul_def]

end PerfectField

end TauCeti
