/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Anisotropic
import Mathlib.Algebra.MvPolynomial.Variables
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.FieldTheory.PurelyInseparable.Exponent
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.LinearAlgebra.QuadraticForm.OddExtension
import TauCeti.RingTheory.MvPolynomial.Line.Restriction

/-!
# Anisotropic forms over algebraic field extensions

A form over a field `K` can acquire a nontrivial zero over an extension `L`. This file gives cases
in which it cannot, so that a zero over `L` descends to a zero over `K`.

* A cubic form that is anisotropic over `K` stays anisotropic over every quadratic extension,
  separable or not. A zero over `L = K(θ)` is a point `a + θ b` of a line defined over `K`. The
  restriction of the form to this line is a polynomial of degree at most three over `K` with the
  root `θ` of degree two, so when it has degree three its remaining root lies in `K`.
* Let `n = 3` if `K` has characteristic two and `n = 2` otherwise. A form of degree `n` that is
  anisotropic over `K` stays anisotropic over every purely inseparable extension, finite or not.
  In characteristic two, a finite purely inseparable extension is a tower of quadratic extensions;
  in the other characteristics it has odd degree, and Springer's theorem applies.

The degree matters in characteristic two: the quadratic form `x² + t y²` over `𝔽₂(t)` is
anisotropic, but it has the zero `(√t, 1)` over the purely inseparable extension `𝔽₂(√t)`. This is
why cubic forms replace quadratic forms over fields of characteristic two. Springer's theorem for
quadratic forms over extensions of odd degree is in
`TauCeti.LinearAlgebra.QuadraticForm.OddExtension`.

## Main results

* `MvPolynomial.IsHomogeneous.anisotropic_map_algebraMap_iff_of_isQuadraticExtension`: descent of
  zeros of cubic forms along quadratic extensions.
* `MvPolynomial.anisotropic_map_algebraMap_iff_forall_finiteDimensional`: anisotropy over an
  algebraic extension can be tested on its finite subextensions.
* `MvPolynomial.IsHomogeneous.anisotropic_map_algebraMap_iff_of_isPurelyInseparable`: descent of
  zeros of forms of degree `n` along purely inseparable extensions. The case of
  characteristic two and the case of the other characteristics are also stated separately, with the
  suffixes `_of_charP_two` and `_of_ringChar_ne_two`.

## References

* B. Poonen, *Uniform first-order definitions in finitely generated fields*, Duke Math. J. 138
  (2007), 1–21, Appendix A, Proposition A.1 and Corollary A.2 (numbering of the first arXiv
  version).
-/

public section

namespace MvPolynomial

variable {σ K : Type*} [Field K] {f : MvPolynomial σ K}

/-- **Cubic forms over quadratic extensions**: a cubic form over a field `K` is anisotropic over a
quadratic extension `L` exactly when it is anisotropic over `K`. The extension may be inseparable,
and `L` may be any reduced quadratic `K`-algebra, such as `K × K`. -/
theorem IsHomogeneous.anisotropic_map_algebraMap_iff_of_isQuadraticExtension
    (hf : f.IsHomogeneous 3) (L : Type*) [CommRing L] [IsReduced L] [Algebra K L]
    [Algebra.IsQuadraticExtension K L] :
    (map (algebraMap K L) f).Anisotropic ↔ f.Anisotropic := by
  have h2 := Algebra.IsQuadraticExtension.finrank_eq_two K L
  have : Nontrivial L := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  have : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  have hinj : Function.Injective (algebraMap K L) := FaithfulSMul.algebraMap_injective K L
  refine ⟨.of_map hinj, fun h ↦ anisotropic_iff.mpr fun v hv ↦ ?_⟩
  -- write the zero as `v = a + θ b` with `a` and `b` defined over `K`
  obtain ⟨θ, hθ⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap K L
  choose b a hab using fun i ↦
    Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul K L hθ (v i)
  obtain rfl : v = algebraMap K L ∘ a + θ • algebraMap K L ∘ b := by
    ext i
    simp [hab i, mul_comm]
  by_cases hb : eval b f = 0
  · obtain rfl := h.eq_zero hb
    have hv0 : algebraMap K L ∘ a + θ • algebraMap K L ∘ (0 : σ → K) = algebraMap K L ∘ a := by
      ext i
      simp
    have ha : a = 0 := h.eq_zero <| hinj <| by rw [map_eval, ← hv0, hv, map_zero]
    ext i
    simp [ha]
  -- the restriction `p` of `f` to the line `a + T b` is a cubic polynomial with root `θ`
  set p := MvPolynomial.aeval
    (fun i ↦ Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) f with hp
  have hroot : Polynomial.aeval θ p = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, eval_map_aeval_C_add_C_mul_X, hv]
  have hdeg : p.natDegree = 3 := natDegree_aeval_C_add_C_mul_X_of_isHomogeneous hf a hb
  -- a root `t` of `p` in `K` gives the zero `a + t b` over `K`, which vanishes, so `v = (θ - t) b`
  obtain ⟨t, ht⟩ := Polynomial.exists_isRoot_of_aeval_eq_zero_of_finrank_lt hdeg.le (by omega) hroot
  have hat : a + t • b = 0 := h.eq_zero <| by
    rw [← eval_aeval_C_add_C_mul_X, ← hp, ht.eq_zero]
  have hv' : algebraMap K L ∘ a + θ • algebraMap K L ∘ b =
      (θ - algebraMap K L t) • algebraMap K L ∘ b := by
    ext i
    have hi := congrArg (algebraMap K L) (congrFun hat i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, Pi.zero_apply,
      map_zero] at hi
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    linear_combination hi
  rw [hv', (hf.map _).eval_smul, ← map_eval] at hv
  have hu : IsUnit (algebraMap K L (eval b f)) := (IsUnit.mk0 _ hb).map _
  have : (θ - algebraMap K L t) ^ 3 = 0 := hu.mul_left_eq_zero.mp hv
  exact absurd ⟨t, (sub_eq_zero.mp (pow_eq_zero_iff three_ne_zero |>.mp this)).symm⟩ hθ

variable {L : Type*} [Field L] [Algebra K L]

/-- Over an algebraic extension `L` of `K`, a polynomial over `K` is anisotropic exactly when it is
anisotropic over every finite subextension of `L`. -/
theorem anisotropic_map_algebraMap_iff_forall_finiteDimensional [Algebra.IsAlgebraic K L] :
    (map (algebraMap K L) f).Anisotropic ↔
      ∀ M : IntermediateField K L, FiniteDimensional K M →
        (map (algebraMap K M) f).Anisotropic := by
  have hmap (M : IntermediateField K L) :
      map (algebraMap M L) (map (algebraMap K M) f) = map (algebraMap K L) f := by
    rw [map_map, ← IsScalarTower.algebraMap_eq]
  refine ⟨fun h M _ ↦ .of_map (algebraMap M L).injective (by rwa [hmap]), fun h ↦
    anisotropic_iff.mpr fun x hx ↦ ?_⟩
  classical
  by_contra hx0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  -- the coordinates outside the finite set `S` do not matter, so replace them by zero
  let S := insert i f.vars
  let M := IntermediateField.adjoin K (x '' S)
  have : FiniteDimensional K M :=
    have := (S.finite_toSet.image x).to_subtype
    IntermediateField.finiteDimensional_adjoin fun y _ ↦ Algebra.IsIntegral.isIntegral y
  let y : σ → M := fun j ↦
    if hj : j ∈ S then ⟨x j, IntermediateField.subset_adjoin K _ ⟨j, hj, rfl⟩⟩ else 0
  have hy (j : σ) (hj : j ∈ S) : algebraMap M L (y j) = x j := by
    simp [y, hj, IntermediateField.algebraMap_apply]
  have hy0 : y = 0 := (h M this).eq_zero <| (algebraMap M L).injective <| by
    rw [map_eval, hmap, map_zero, ← hx]
    exact eval₂Hom_congr' rfl
      (fun j hj _ ↦ hy j (Finset.mem_insert_of_mem (vars_map f _ hj))) rfl
  exact hi (by simpa [hy0] using (hy i (Finset.mem_insert_self i _)).symm)

universe v in
/-- The finite case in characteristic two, by induction on the degree. The base field `M` lies in
the universe of `L`, so that it can run through the intermediate fields of a tower. -/
private theorem IsHomogeneous.anisotropic_map_algebraMap_of_charP_two {L : Type v} [Field L]
    (M : Type v) [Field M] [CharP M 2] [Algebra M L] [FiniteDimensional M L]
    [IsPurelyInseparable M L] {g : MvPolynomial σ M} (hg : g.IsHomogeneous 3)
    (h : g.Anisotropic) : (map (algebraMap M L) g).Anisotropic := by
  induction hn : Module.finrank M L using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    by_cases h1 : Module.finrank M L = 1
    · -- `L = M`
      let e := AlgEquiv.ofBijective (Algebra.ofId M L)
        (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h1)
      exact e.anisotropic_map_algebraMap_iff.mpr (by rwa [Algebra.algebraMap_self, map_id])
    · -- `L` contains a quadratic extension `N` of `M`
      obtain ⟨N, -, hN⟩ :=
        TauCeti.IsPurelyInseparable.exists_prime_finrank_eq_expChar M L 2 h1
      have : Algebra.IsQuadraticExtension M N := ⟨hN⟩
      have : CharP N 2 := charP_of_injective_algebraMap (algebraMap M N).injective 2
      have hlt : Module.finrank N L < n := by
        have hmul := Module.finrank_mul_finrank M N L
        rw [hN, hn] at hmul
        have := Module.finrank_pos (R := N) (M := L)
        omega
      have := ih _ hlt N (hg.map _)
        ((hg.anisotropic_map_algebraMap_iff_of_isQuadraticExtension N).mpr h) rfl
      rwa [map_map, ← IsScalarTower.algebraMap_eq] at this

variable (L) [IsPurelyInseparable K L]

/-- **Inseparable descent for cubic forms in characteristic two**: over a purely inseparable
extension of a field `K` of characteristic two, a cubic form over `K` is anisotropic exactly when it
is anisotropic over `K`. -/
theorem IsHomogeneous.anisotropic_map_algebraMap_iff_of_isPurelyInseparable_of_charP_two
    [CharP K 2] (hf : f.IsHomogeneous 3) :
    (map (algebraMap K L) f).Anisotropic ↔ f.Anisotropic := by
  refine ⟨.of_map (algebraMap K L).injective, fun h ↦ ?_⟩
  refine anisotropic_map_algebraMap_iff_forall_finiteDimensional.mpr fun M _ ↦ ?_
  -- replace `K` by its copy in the universe of `M`
  let B : IntermediateField K M := ⊥
  have : CharP B 2 := charP_of_injective_algebraMap (algebraMap K B).injective 2
  have hB : (map (algebraMap K B) f).Anisotropic :=
    (IntermediateField.botEquiv K M).symm.anisotropic_map_algebraMap_iff.mpr
      (by rwa [Algebra.algebraMap_self, map_id])
  have hM := (hf.map _).anisotropic_map_algebraMap_of_charP_two (L := M) B hB
  rwa [map_map, ← IsScalarTower.algebraMap_eq] at hM

/-- **Inseparable descent for quadratic forms**: over a purely inseparable extension of a field `K`
of characteristic different from two, a homogeneous polynomial of degree two over `K` is anisotropic
exactly when it is anisotropic over `K`. -/
theorem IsHomogeneous.anisotropic_map_algebraMap_iff_of_isPurelyInseparable_of_ringChar_ne_two
    (hK : ringChar K ≠ 2) (hf : f.IsHomogeneous 2) :
    (map (algebraMap K L) f).Anisotropic ↔ f.Anisotropic := by
  refine ⟨.of_map (algebraMap K L).injective, fun h ↦ ?_⟩
  refine anisotropic_map_algebraMap_iff_forall_finiteDimensional.mpr fun M _ ↦ ?_
  -- the degree of `M` over `K` is a power of the exponential characteristic, which is odd
  obtain ⟨k, hk⟩ := IsPurelyInseparable.finrank_eq_pow K M (ringExpChar K)
  have hodd : Odd (ringExpChar K) := by
    rcases expChar_is_prime_or_one K (ringExpChar K) with hp | hp
    · refine hp.odd_of_ne_two fun h2 ↦ hK ?_
      grind [ringExpChar]
    · simp [hp]
  exact (hf.anisotropic_map_algebraMap_iff_of_odd_finrank M (hk ▸ hodd.pow)).mpr h

/-- **Inseparable descent** (Poonen, Corollary A.2): let `n = 3` if the field `K` has characteristic
two and `n = 2` otherwise. A form of degree `n` over `K` is anisotropic over a purely inseparable
extension of `K` exactly when it is anisotropic over `K`. -/
theorem IsHomogeneous.anisotropic_map_algebraMap_iff_of_isPurelyInseparable
    (hf : f.IsHomogeneous (if ringChar K = 2 then 3 else 2)) :
    (map (algebraMap K L) f).Anisotropic ↔ f.Anisotropic := by
  split_ifs at hf with hK
  · have := ringChar.of_eq hK
    exact hf.anisotropic_map_algebraMap_iff_of_isPurelyInseparable_of_charP_two L
  · exact hf.anisotropic_map_algebraMap_iff_of_isPurelyInseparable_of_ringChar_ne_two L hK

end MvPolynomial
