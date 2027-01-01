/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import TauCeti.RingTheory.PolynomialLaw.Determinant.BaseChange
public import TauCeti.RingTheory.PolynomialLaw.Determinant.Kernel
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.RingTheory.PolynomialLaw.Kernel.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.Normal.Closure
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Scalar extension of determinant kernels

These results transport kernel membership through scalar extension and detect the original
kernel from the extended determinant law.

## Main results

* `TauCeti.Determinant.baseChange_toLaw_ker_le_toLaw_ker_baseChange`: the scalar extension of
  the kernel lies in the kernel of the extended determinant law.
* `TauCeti.Determinant.one_tmul_mem_ker_baseChange`: tensoring a kernel element with `1` over
  a commutative algebra gives an element of the extended kernel.
* `TauCeti.Determinant.map_mem_ker_baseChange`: scalar algebra maps preserve kernel membership.
* `TauCeti.Determinant.map_mem_ker_baseChange_iff`: scalar maps from a field to a nontrivial
  commutative algebra also reflect kernel membership.
* `TauCeti.Determinant.one_tmul_mem_ker_baseChange_iff`: over a field, tensoring with `1` into a
  nontrivial commutative algebra detects membership in the original kernel.
* `TauCeti.Determinant.toLaw_ker_baseChange`: over a separable field extension, the kernel of
  the extended law is the scalar extension of the original kernel.

## Implementation notes

Over a finite Galois extension, the trace-dual basis recovers the coefficients of a tensor
in the extended kernel. For a separable extension, the finitely many coefficients of a tensor
can be represented over a finite Galois subextension of an algebraic closure.

## References

* G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, arXiv:0809.0415, Lemma 2.8.
-/

public section

open TensorProduct

universe v

namespace TauCeti.Determinant

variable {k E : Type*} [CommSemiring k] [CommSemiring E] [Algebra k E]
  {R : Type*} [Semiring R] [Algebra k R] {d : ℕ}

private theorem toFun_one_add_tmul_mul_baseChange_iff (D : Determinant k R d)
    {T : Type*} [CommSemiring T] [Algebra k T] [Algebra E T] [IsScalarTower k E T]
    (x : E ⊗[k] R) (y : T ⊗[E] (E ⊗[k] R)) :
    (D.baseChange E).toLaw.toFun T (1 + (1 ⊗ₜ x) * y) = 1 ↔
      D.toLaw.toFun T (1 + Algebra.TensorProduct.map
        (IsScalarTower.toAlgHom k E T) (AlgHom.id k R) x *
        TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv k E R T y) = 1 := by
  let e := TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv k E R T
  have hx : e ((1 : T) ⊗ₜ[E] x) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k E T) (AlgHom.id k R) x := by
    apply e.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    exact (Algebra.TensorProduct.baseChangeTowerAlgEquiv_symm_rTensor k E R T x).symm
  have h : Algebra.TensorProduct.rid E E T
        ((D.baseChange E).toLaw.toFun T (1 + (1 ⊗ₜ x) * y)) =
      Algebra.TensorProduct.rid k k T (D.toLaw.toFun T (e (1 + (1 ⊗ₜ x) * y))) := by
    have hh := D.rid_toFun_baseChange (S := E) (T := T) (1 + (1 ⊗ₜ x) * y)
    rw [← TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv_toLinearEquiv] at hh
    exact hh
  have hc : e (1 + (1 ⊗ₜ x) * y) =
      1 + Algebra.TensorProduct.map (IsScalarTower.toAlgHom k E T) (AlgHom.id k R) x * e y := by
    rw [map_add, _root_.map_one, _root_.map_mul, hx]
  rw [← hc]
  constructor
  · intro h'
    apply (Algebra.TensorProduct.rid k k T).injective
    rw [← h, h', _root_.map_one, _root_.map_one]
  · intro h'
    apply (Algebra.TensorProduct.rid E E T).injective
    rw [h, h', _root_.map_one, _root_.map_one]

section RingScalars

variable {E : Type v} [CommRing E] [Algebra k E]

private theorem mem_ker_baseChange_iff_forall (D : Determinant k R d) (x : E ⊗[k] R) :
    x ∈ (D.baseChange E).toLaw.ker ↔
      ∀ (T : Type v) [CommSemiring T] [Algebra E T] (y : T ⊗[E] (E ⊗[k] R)),
        letI : Algebra k T := Algebra.compHom T (algebraMap k E)
        letI : IsScalarTower k E T := IsScalarTower.of_algebraMap_eq' rfl
        D.toLaw.toFun T (1 + Algebra.TensorProduct.map
          (IsScalarTower.toAlgHom k E T) (AlgHom.id k R) x *
          TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv k E R T y) = 1 := by
  rw [mem_ker_iff_forall_toFun_one_add_tmul_mul]
  constructor <;> intro h T _ _ y
  · let : Algebra k T := Algebra.compHom T (algebraMap k E)
    let : IsScalarTower k E T := IsScalarTower.of_algebraMap_eq' rfl
    exact (toFun_one_add_tmul_mul_baseChange_iff D x y).mp (h T y)
  · let : Algebra k T := Algebra.compHom T (algebraMap k E)
    let : IsScalarTower k E T := IsScalarTower.of_algebraMap_eq' rfl
    exact (toFun_one_add_tmul_mul_baseChange_iff D x y).mpr (h T y)

private theorem toFun_one_add_map_mul_of_mem_ker_baseChange (D : Determinant k R d)
    {x : E ⊗[k] R} (hx : x ∈ (D.baseChange E).toLaw.ker)
    {T : Type*} [CommSemiring T] [Algebra k T] (f : E →ₐ[k] T) (y : T ⊗[k] R) :
    D.toLaw.toFun T (1 + Algebra.TensorProduct.map f (AlgHom.id k R) x * y) = 1 := by
  let : Algebra E T := f.toRingHom.toAlgebra
  let : IsScalarTower k E T := IsScalarTower.of_algHom f
  let e := TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv k E R T
  have hy := (toFun_one_add_tmul_mul_baseChange_iff D x (e.symm y)).mp
    (toFun_one_add_tmul_mul_of_mem_ker hx (e.symm y))
  have hf : IsScalarTower.toAlgHom k E T = f := by
    ext a
    rw [IsScalarTower.toAlgHom_apply]
    exact DFunLike.congr_fun (RingHom.algebraMap_toAlgebra f.toRingHom) a
  simpa only [hf, AlgEquiv.apply_symm_apply, e] using hy

end RingScalars

/-- Extending scalars to a commutative algebra carries the original kernel into the kernel
of the extended determinant law. -/
theorem baseChange_toLaw_ker_le_toLaw_ker_baseChange (D : Determinant k R d) :
    D.toLaw.ker.baseChange E ≤ (D.baseChange E).toLaw.ker := by
  rw [toLaw_baseChange]
  exact D.toLaw.baseChange_ker_le_ker_baseChange.trans (PolynomialLaw.ker_le_ker_comp _ _)

/-- The unit pure tensor of an element of the determinant kernel belongs to the extended
kernel over a commutative algebra. -/
theorem one_tmul_mem_ker_baseChange (D : Determinant k R d) {x : R} (hx : x ∈ D.toLaw.ker) :
    (1 ⊗ₜ[k] x : E ⊗[k] R) ∈ (D.baseChange E).toLaw.ker :=
  D.baseChange_toLaw_ker_le_toLaw_ker_baseChange (Submodule.tmul_mem_baseChange_of_mem 1 hx)

/-- A homomorphism of commutative `k`-algebras preserves membership in the kernel of the
extended determinant law. -/
theorem map_mem_ker_baseChange (D : Determinant k R d)
    {L : Type*} [CommSemiring L] [Algebra k L] (f : E →ₐ[k] L)
    {x : E ⊗[k] R} (hx : x ∈ (D.baseChange E).toLaw.ker) :
    Algebra.TensorProduct.map f (AlgHom.id k R) x ∈ (D.baseChange L).toLaw.ker := by
  let : Algebra E L := f.toRingHom.toAlgebra
  let : IsScalarTower k E L := IsScalarTower.of_algHom f
  let e := TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv k E R L
  have hf : IsScalarTower.toAlgHom k E L = f := by
    ext a
    rw [IsScalarTower.toAlgHom_apply]
    exact DFunLike.congr_fun (RingHom.algebraMap_toAlgebra f.toRingHom) a
  have he : e ((1 : L) ⊗ₜ[E] x) = Algebra.TensorProduct.map f (AlgHom.id k R) x := by
    apply e.symm.injective
    rw [AlgEquiv.symm_apply_apply, ← hf]
    exact (Algebra.TensorProduct.baseChangeTowerAlgEquiv_symm_rTensor k E R L x).symm
  have h := (D.baseChange E).one_tmul_mem_ker_baseChange (E := L) hx
  rw [baseChange_baseChange, toLaw_comap,
    PolynomialLaw.ker_comp_toPolynomialLaw_of_surjective _ e.surjective,
    Submodule.mem_comap] at h
  dsimp only [e] at he
  simpa only [AlgHom.toLinearMap_apply, AlgEquiv.toAlgHom_apply, he] using h

/-- A homomorphism of commutative `k`-algebras from a field to a nontrivial target
preserves and reflects membership in the kernel of the extended determinant law. -/
@[simp]
theorem map_mem_ker_baseChange_iff {k E L : Type*} [CommSemiring k] [Field E] [CommSemiring L]
    [Nontrivial L] [Algebra k E] [Algebra k L] {R : Type*} [Semiring R] [Algebra k R] {d : ℕ}
    (D : Determinant k R d) (f : E →ₐ[k] L) (x : E ⊗[k] R) :
    Algebra.TensorProduct.map f (AlgHom.id k R) x ∈ (D.baseChange L).toLaw.ker ↔
      x ∈ (D.baseChange E).toLaw.ker := by
  refine ⟨fun hx => ?_, D.map_mem_ker_baseChange f⟩
  apply (mem_ker_baseChange_iff_forall D x).mpr
  intro T _ _ y
  let : Algebra k T := Algebra.compHom T (algebraMap k E)
  let : IsScalarTower k E T := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra E L := f.toRingHom.toAlgebra
  let : IsScalarTower k E L := IsScalarTower.of_algHom f
  let : CommRing L := (algebraMap E L).commSemiringToCommRing
  let : CommRing T := (algebraMap E T).commSemiringToCommRing
  let U := L ⊗[E] T
  let : IsScalarTower k E U := inferInstanceAs (IsScalarTower k E (L ⊗[E] T))
  let g := IsScalarTower.toAlgHom k E T
  let i : T →ₐ[k] U := (Algebra.TensorProduct.includeRight : T →ₐ[E] U).restrictScalars k
  let j : L →ₐ[k] U := (Algebra.TensorProduct.includeLeft : L →ₐ[E] U).restrictScalars k
  have hi : Function.Injective i := by
    simpa only [i, AlgHom.coe_restrictScalars'] using
      Algebra.TensorProduct.includeRight_injective (R := E) (A := L) (B := T)
        (algebraMap E L).injective
  have hc : j.comp f = i.comp g := by
    apply AlgHom.ext
    intro a
    simp only [i, j, g, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      IsScalarTower.toAlgHom_apply]
    have ha : algebraMap E L a = f a := by
      exact DFunLike.congr_fun (RingHom.algebraMap_toAlgebra f.toRingHom) a
    rw [← ha, ← Algebra.TensorProduct.algebraMap_apply,
      ← Algebra.TensorProduct.algebraMap_apply']
  let m := Algebra.TensorProduct.map i (AlgHom.id k R)
  have he : Algebra.TensorProduct.map j (AlgHom.id k R)
        (Algebra.TensorProduct.map f (AlgHom.id k R) x) =
      m (Algebra.TensorProduct.map g (AlgHom.id k R) x) := by
    have hm := Algebra.TensorProduct.map_comp_map_of_comp_eq_left (AlgHom.id k R) hc.symm
    simpa only [AlgHom.comp_apply, m] using AlgHom.congr_fun hm x
  let z := TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv k E R T y
  have h := toFun_one_add_map_mul_of_mem_ker_baseChange D hx j (m z)
  rw [he, ← _root_.map_mul, ← _root_.map_one m, ← map_add] at h
  have hnat := D.toLaw.isCompat_apply i (1 + Algebra.TensorProduct.map g (AlgHom.id k R) x * z)
  rw [AlgHom.rTensor_toLinearMap_apply, AlgHom.rTensor_toLinearMap_apply] at hnat
  apply (Module.Flat.rTensor_preserves_injective_linearMap i.toLinearMap hi)
  rw [AlgHom.rTensor_toLinearMap_apply, AlgHom.rTensor_toLinearMap_apply]
  rw [hnat, _root_.map_one]
  exact h

/-- An element is in the determinant kernel exactly when its unit pure tensor is in the
extended kernel over a nontrivial commutative algebra over the ground field. -/
@[simp]
theorem one_tmul_mem_ker_baseChange_iff {k E : Type*} [Field k] [CommSemiring E] [Nontrivial E]
    [Algebra k E] {R : Type*} [Semiring R] [Algebra k R] {d : ℕ} (D : Determinant k R d) (x : R) :
    (1 ⊗ₜ[k] x : E ⊗[k] R) ∈ (D.baseChange E).toLaw.ker ↔ x ∈ D.toLaw.ker := by
  let f : k →ₐ[k] E := Algebra.ofId k E
  let e := (Algebra.TensorProduct.lid k R).symm
  have hker : (D.baseChange k).toLaw.ker.comap e.toAlgHom.toLinearMap = D.toLaw.ker := by
    rw [← PolynomialLaw.ker_comp_toPolynomialLaw_of_surjective
      (u := e.toAlgHom.toLinearMap) _ e.surjective, ← toLaw_comap]
    exact congrArg (fun D' : Determinant k R d => D'.toLaw.ker) D.comap_baseChange_self
  have h : (1 ⊗ₜ[k] x : k ⊗[k] R) ∈ (D.baseChange k).toLaw.ker ↔ x ∈ D.toLaw.ker := by
    simpa [e] using SetLike.ext_iff.mp hker x
  rw [← h]
  simpa only [Algebra.TensorProduct.map_tmul, _root_.map_one, AlgHom.id_apply] using
    D.map_mem_ker_baseChange_iff f (1 ⊗ₜ[k] x)

private theorem mem_baseChange_ker_of_isGalois {k E : Type*} [Field k] [Field E]
    [Algebra k E] [FiniteDimensional k E] [IsGalois k E]
    {R : Type*} [Semiring R] [Algebra k R] {d : ℕ} (D : Determinant k R d)
    {x : E ⊗[k] R} (hx : x ∈ (D.baseChange E).toLaw.ker) :
    x ∈ D.toLaw.ker.baseChange E := by
  classical
  let b := Module.finBasis k E
  obtain ⟨r, hr⟩ := TensorProduct.eq_repr_basis_left b x
  rw [Finsupp.sum_fintype _ _ (by simp)] at hr
  subst x
  have hr (i : Fin (Module.finrank k E)) : r i ∈ D.toLaw.ker := by
    apply (D.one_tmul_mem_ker_baseChange_iff (E := E) (r i)).mp
    have hsum : (∑ σ : E ≃ₐ[k] E, σ (b.traceDual i) •
        Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k R) (∑ j, b j ⊗ₜ[k] r j)) ∈
        (D.baseChange E).toLaw.ker :=
      Submodule.sum_mem _ fun σ _ =>
        Submodule.smul_mem _ _ (D.map_mem_ker_baseChange σ.toAlgHom hx)
    convert hsum using 1
    symm
    calc
      _ = ∑ σ : E ≃ₐ[k] E, ∑ j, σ (b.traceDual i * b j) ⊗ₜ[k] r j := by
        simp only [map_sum, Finset.smul_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          smul_tmul', smul_eq_mul, _root_.map_mul, AlgEquiv.toAlgHom_apply]
      _ = ∑ j, algebraMap k E (Algebra.trace k E (b.traceDual i * b j)) ⊗ₜ[k] r j := by
        rw [Finset.sum_comm]
        simp only [← sum_tmul]
        simp only [← trace_eq_sum_automorphisms]
      _ = 1 ⊗ₜ[k] r i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [hji]
        · simp
  exact Submodule.sum_mem _ fun i _ => Submodule.tmul_mem_baseChange_of_mem (b i) (hr i)

section Separable

variable {k K R : Type*} [Field k] [Field K] [Algebra k K] [Semiring R] [Algebra k R]
  {d : ℕ} (D : Determinant k R d)

private theorem mem_baseChange_ker_of_mem_ker_baseChange [Algebra.IsSeparable k K]
    {x : K ⊗[k] R} (hx : x ∈ (D.baseChange K).toLaw.ker) :
    x ∈ D.toLaw.ker.baseChange K := by
  classical
  let Ω := AlgebraicClosure K
  let : IsScalarTower k K Ω := inferInstanceAs (IsScalarTower k K (AlgebraicClosure K))
  let f := IsScalarTower.toAlgHom k K Ω
  obtain ⟨n, a, r, hxr⟩ := TensorProduct.exists_sum_tmul_eq x
  let s : Finset Ω := Finset.univ.image fun i : Fin n => f (a i)
  obtain ⟨F, _, _, hF⟩ := TauCeti.exists_isGalois_superset s.finite_toSet (by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨IsSeparable.map f f.injective (Algebra.IsSeparable.isSeparable k (a i)),
      IsAlgClosed.splits _⟩)
  let aF (i : Fin n) : F := ⟨f (a i), hF (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩
  let xF : F ⊗[k] R := ∑ i, aF i ⊗ₜ[k] r i
  let g : F →ₐ[k] Ω := F.val
  have hxF : Algebra.TensorProduct.map g (AlgHom.id k R) xF =
      Algebra.TensorProduct.map f (AlgHom.id k R) x := by
    rw [hxr]
    simp [xF, g, aF]
  have hFker : xF ∈ (D.baseChange F).toLaw.ker := by
    apply (D.map_mem_ker_baseChange_iff g xF).mp
    rw [hxF]
    exact D.map_mem_ker_baseChange f hx
  have hFbase : xF ∈ LinearMap.range (D.toLaw.ker.subtype.lTensor F) := by
    simpa only [Submodule.baseChange, LinearMap.mem_range, LinearMap.baseChange_eq_lTensor] using
      mem_baseChange_ker_of_isGalois D hFker
  obtain ⟨w, hw⟩ := hFbase
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective f.toLinearMap
    (LinearMap.ker_eq_bot.mpr f.injective)
  have hret : (p.rTensor R).comp (f.toLinearMap.rTensor R) = LinearMap.id := by
    rw [← LinearMap.rTensor_comp, hp, LinearMap.rTensor_id]
  let q := p.comp g.toLinearMap
  have heq : (D.toLaw.ker.subtype.lTensor K).comp (q.rTensor D.toLaw.ker) =
      (p.rTensor R).comp ((g.toLinearMap.rTensor R).comp (D.toLaw.ker.subtype.lTensor F)) := by
    simp only [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor,
      LinearMap.rTensor_comp_map, q]
  simp only [Submodule.baseChange, LinearMap.mem_range, LinearMap.baseChange_eq_lTensor]
  refine ⟨q.rTensor D.toLaw.ker w, ?_⟩
  have hback : p.rTensor R (Algebra.TensorProduct.map f (AlgHom.id k R) x) = x := by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, AlgHom.rTensor_toLinearMap_apply] using
      LinearMap.congr_fun hret x
  rw [← hback, ← hxF, ← hw]
  simpa only [LinearMap.comp_apply, AlgHom.rTensor_toLinearMap_apply] using
    LinearMap.congr_fun heq w

/-- Over a separable extension of fields, the kernel of the extended determinant law
equals the scalar extension of the original kernel. -/
theorem toLaw_ker_baseChange [Algebra.IsSeparable k K] :
    (D.baseChange K).toLaw.ker = D.toLaw.ker.baseChange K :=
  le_antisymm (fun _ => mem_baseChange_ker_of_mem_ker_baseChange D)
    D.baseChange_toLaw_ker_le_toLaw_ker_baseChange

end Separable

end TauCeti.Determinant
