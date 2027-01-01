/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import TauCeti.RingTheory.PolynomialLaw.Determinant.BaseChange
public import TauCeti.RingTheory.PolynomialLaw.Determinant.Kernel
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.Normal.Closure
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Scalar extension of determinant kernels

Kernel membership is preserved by scalar algebra homomorphisms and reflected by extensions
of fields. Over a finite Galois extension, the trace-dual basis recovers the coefficients
of a tensor in the extended kernel. Every tensor over a separable algebraic extension
can be represented over a finite Galois subextension of an algebraic closure.

* `TauCeti.Determinant.coe_ker_baseChange`: the extended kernel is the image of
  the tensor product of the original kernel with the extended field.

## References

* G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, arXiv:0809.0415, Lemma 2.8.
-/

public section

open TensorProduct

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

variable {E : Type*} [CommRing E] [Algebra k E]

private theorem toFun_one_add_map_mul_of_mem_ker_baseChange (D : Determinant k R d)
    {x : E ⊗[k] R} (hx : x ∈ (D.baseChange E).toLaw.ker)
    {T : Type*} [CommSemiring T] [Algebra k T] (f : E →ₐ[k] T) (y : T ⊗[k] R) :
    D.toLaw.toFun T (1 + Algebra.TensorProduct.map f (AlgHom.id k R) x * y) = 1 := by
  let : Algebra E T := f.toRingHom.toAlgebra
  let : IsScalarTower k E T := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  let e := TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv k E R T
  have hy := (toFun_one_add_tmul_mul_baseChange_iff D x (e.symm y)).mp
    (toFun_one_add_tmul_mul_of_mem_ker hx (e.symm y))
  have hf : IsScalarTower.toAlgHom k E T = f := AlgHom.ext fun _ => rfl
  simpa only [hf, AlgEquiv.apply_symm_apply, e] using hy

/-- Kernel membership after scalar extension is preserved under homomorphisms of scalars. -/
theorem map_mem_ker_baseChange (D : Determinant k R d)
    {L : Type*} [CommRing L] [Algebra k L] (f : E →ₐ[k] L)
    {x : E ⊗[k] R} (hx : x ∈ (D.baseChange E).toLaw.ker) :
    Algebra.TensorProduct.map f (AlgHom.id k R) x ∈ (D.baseChange L).toLaw.ker := by
  apply (mem_ker_iff_forall_toFun_one_add_tmul_mul (D.baseChange L)).mpr
  intro T _ _ y
  let : Algebra k T := (algebraMap L T).comp (algebraMap k L) |>.toAlgebra
  let : IsScalarTower k L T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g := IsScalarTower.toAlgHom k L T
  apply (toFun_one_add_tmul_mul_baseChange_iff D _ y).mpr
  have hc : (Algebra.TensorProduct.map g (AlgHom.id k R))
      (Algebra.TensorProduct.map f (AlgHom.id k R) x) =
      Algebra.TensorProduct.map (g.comp f) (AlgHom.id k R) x := by
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  rw [hc]
  exact toFun_one_add_map_mul_of_mem_ker_baseChange D hx (g.comp f) _

end RingScalars

/-- A unit pure tensor of an element in the determinant kernel belongs to the extended kernel. -/
theorem one_tmul_mem_ker_baseChange {k E : Type*} [CommRing k] [CommRing E] [Algebra k E]
    {R : Type*} [Semiring R] [Algebra k R] {d : ℕ} (D : Determinant k R d)
    {x : R} (hx : x ∈ D.toLaw.ker) :
    (1 ⊗ₜ[k] x : E ⊗[k] R) ∈ (D.baseChange E).toLaw.ker := by
  apply (mem_ker_iff_forall_toFun_one_add_tmul_mul (D.baseChange E)).mpr
  intro T _ _ y
  let : Algebra k T := ((algebraMap E T).comp (algebraMap k E)).toAlgebra
  let : IsScalarTower k E T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply (toFun_one_add_tmul_mul_baseChange_iff D _ y).mpr
  rw [Algebra.TensorProduct.map_tmul, _root_.map_one, AlgHom.id_apply]
  exact toFun_one_add_tmul_mul_of_mem_ker hx _

/-- Scalar extension from a field to a nontrivial algebra preserves and reflects membership
in the kernel of the base-changed determinant. -/
theorem map_mem_ker_baseChange_iff {k E L : Type*} [CommSemiring k] [Field E] [CommRing L]
    [Nontrivial L] [Algebra k E] [Algebra k L] {R : Type*} [Semiring R] [Algebra k R] {d : ℕ}
    (D : Determinant k R d) (f : E →ₐ[k] L) (x : E ⊗[k] R) :
    Algebra.TensorProduct.map f (AlgHom.id k R) x ∈ (D.baseChange L).toLaw.ker ↔
      x ∈ (D.baseChange E).toLaw.ker := by
  refine ⟨fun hx => ?_, D.map_mem_ker_baseChange f⟩
  apply (mem_ker_iff_forall_toFun_one_add_tmul_mul (D.baseChange E)).mpr
  intro T _ _ y
  let : Algebra k T := ((algebraMap E T).comp (algebraMap k E)).toAlgebra
  let : IsScalarTower k E T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra E L := f.toRingHom.toAlgebra
  let : IsScalarTower k E L := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  let : CommRing T := (algebraMap E T).commSemiringToCommRing
  let U := L ⊗[E] T
  let : IsScalarTower k E U := inferInstanceAs (IsScalarTower k E (L ⊗[E] T))
  let g := IsScalarTower.toAlgHom k E T
  let i : T →ₐ[k] U := (Algebra.TensorProduct.includeRight : T →ₐ[E] U).restrictScalars k
  let j : L →ₐ[k] U := (Algebra.TensorProduct.includeLeft : L →ₐ[E] U).restrictScalars k
  have hi : Function.Injective i := by
    exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := E) (B := L) T
  have hc : j.comp f = i.comp g := by
    apply AlgHom.ext
    intro a
    -- Expose the two inclusions on pure tensors to use the balancing identity.
    change f a ⊗ₜ[E] (1 : T) = (1 : L) ⊗ₜ[E] algebraMap E T a
    -- The algebra structure on L is induced by f.
    have ha : f a = algebraMap E L a := rfl
    rw [ha, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      ← smul_tmul]
  let m := Algebra.TensorProduct.map i (AlgHom.id k R)
  have he : Algebra.TensorProduct.map j (AlgHom.id k R)
        (Algebra.TensorProduct.map f (AlgHom.id k R) x) =
      m (Algebra.TensorProduct.map g (AlgHom.id k R) x) := by
    simp only [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, hc, m]
  apply (toFun_one_add_tmul_mul_baseChange_iff D x y).mpr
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
theorem one_tmul_mem_ker_baseChange_iff {k E : Type*} [Field k] [CommRing E] [Nontrivial E]
    [Algebra k E] {R : Type*} [Semiring R] [Algebra k R] {d : ℕ} (D : Determinant k R d) (x : R) :
    (1 ⊗ₜ[k] x : E ⊗[k] R) ∈ (D.baseChange E).toLaw.ker ↔ x ∈ D.toLaw.ker := by
  refine ⟨fun hx => ?_, D.one_tmul_mem_ker_baseChange⟩
  let f : k →ₐ[k] E := Algebra.ofId k E
  have h : (1 ⊗ₜ[k] x : k ⊗[k] R) ∈ (D.baseChange k).toLaw.ker := by
    apply (D.map_mem_ker_baseChange_iff f _).mp
    simpa only [Algebra.TensorProduct.map_tmul, _root_.map_one, AlgHom.id_apply] using hx
  apply (mem_ker_iff_forall_toFun_one_add_tmul_mul D).mpr
  intro T _ _ y
  simpa only [Algebra.TensorProduct.map_tmul, _root_.map_one, AlgHom.id_apply] using
    toFun_one_add_map_mul_of_mem_ker_baseChange D h (Algebra.ofId k T) y

private theorem mem_range_lTensor_ker_of_isGalois {k E : Type*} [Field k] [Field E]
    [Algebra k E] [FiniteDimensional k E] [IsGalois k E]
    {R : Type*} [Semiring R] [Algebra k R] {d : ℕ} (D : Determinant k R d)
    {x : E ⊗[k] R} (hx : x ∈ (D.baseChange E).toLaw.ker) :
    x ∈ LinearMap.range (D.toLaw.ker.subtype.lTensor E) := by
  classical
  let b := Module.finBasis k E
  obtain ⟨r, rfl⟩ : ∃ r : Fin (Module.finrank k E) → R, x = ∑ i, b i ⊗ₜ[k] r i := by
    clear hx
    induction x using TensorProduct.inductionOn with
    | tmul a r =>
      refine ⟨fun i => b.repr a i • r, ?_⟩
      calc
        a ⊗ₜ[k] r = (∑ i, b.repr a i • b i) ⊗ₜ[k] r := by rw [b.sum_repr]
        _ = ∑ i, b i ⊗ₜ[k] (b.repr a i • r) := by
          simp only [sum_tmul, ← smul_tmul]
    | add z w hz hw =>
      obtain ⟨r, rfl⟩ := hz
      obtain ⟨s, rfl⟩ := hw
      exact ⟨fun i => r i + s i, by simp only [tmul_add, Finset.sum_add_distrib]⟩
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
  refine ⟨∑ i, b i ⊗ₜ[k] (⟨r i, hr i⟩ : D.toLaw.ker), ?_⟩
  simp

section Separable

variable {k K R : Type*} [Field k] [Field K] [Algebra k K] [Ring R] [Algebra k R]
  {d : ℕ} (D : Determinant k R d)

private theorem mem_range_lTensor_ker_of_mem_ker_baseChange [Algebra.IsSeparable k K]
    {x : K ⊗[k] R} (hx : x ∈ (D.baseChange K).toLaw.ker) :
    x ∈ LinearMap.range (D.toLaw.ker.subtype.lTensor K) := by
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
  obtain ⟨w, hw⟩ := mem_range_lTensor_ker_of_isGalois D hFker
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective f.toLinearMap
    (LinearMap.ker_eq_bot.mpr f.injective)
  have hret : (p.rTensor R).comp (f.toLinearMap.rTensor R) = LinearMap.id := by
    rw [← LinearMap.rTensor_comp, hp, LinearMap.rTensor_id]
  let q := p.comp g.toLinearMap
  have heq : (D.toLaw.ker.subtype.lTensor K).comp (q.rTensor D.toLaw.ker) =
      (p.rTensor R).comp ((g.toLinearMap.rTensor R).comp (D.toLaw.ker.subtype.lTensor F)) := by
    simp only [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor,
      LinearMap.rTensor_comp_map, q]
  refine ⟨q.rTensor D.toLaw.ker w, ?_⟩
  have hback : p.rTensor R (Algebra.TensorProduct.map f (AlgHom.id k R) x) = x := by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, AlgHom.rTensor_toLinearMap_apply] using
      LinearMap.congr_fun hret x
  rw [← hback, ← hxF, ← hw]
  simpa only [LinearMap.comp_apply, AlgHom.rTensor_toLinearMap_apply] using
    LinearMap.congr_fun heq w

/-- Under separable algebraic extension of scalars, the two-sided determinant kernel is the
image of the tensor product of its original kernel with the extended field. -/
theorem coe_ker_baseChange [Algebra.IsSeparable k K] :
    ((D.baseChange K).ker : Set (K ⊗[k] R)) =
      (LinearMap.range (D.toLaw.ker.subtype.lTensor K) : Set (K ⊗[k] R)) := by
  ext x
  simp only [SetLike.mem_coe, mem_ker]
  refine ⟨mem_range_lTensor_ker_of_mem_ker_baseChange D, ?_⟩
  rintro ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simpa only [LinearMap.lTensor_tmul, Submodule.subtype_apply, smul_tmul', smul_eq_mul,
      mul_one] using Submodule.smul_mem (D.baseChange K).toLaw.ker a
        (D.one_tmul_mem_ker_baseChange (E := K) b.property)
  | add z w hz hw => simpa only [map_add] using Submodule.add_mem _ hz hw

end Separable

end TauCeti.Determinant
