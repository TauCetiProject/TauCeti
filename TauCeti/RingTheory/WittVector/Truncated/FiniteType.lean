/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CharP.Frobenius.Finite
public import TauCeti.RingTheory.WittVector.Truncated.Verschiebung

import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Noetherian.OfPrime
import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# Finiteness for truncated Witt rings

For a ring `A` killed by `p` with finite Frobenius, a ring map into `Wₙ(A)` of positive
length is finite exactly when its composite with the zeroth coordinate is finite.
The same criterion holds for finite type. In particular, if `A` is of finite type over
a perfect ring `k` of characteristic `p`, then `Wₙ(A)` is of finite type over `Wₙ(k)`.
This gives the affine finite-type assertion for Witt schemes. If `A` is Noetherian
and has finite Frobenius, then `Wₙ(A)` is also Noetherian.

In the Verschiebung sequence, scalars act on the kernel through Witt Frobenius.
Thus each induction step twists the action on the zeroth coordinate by one more
power of Frobenius on `A`.

## References

* A. Chatzistamatiou and K. Rülling, *Hodge-Witt cohomology and Witt-rational
  singularities*, §1.1.
-/

public section

namespace TruncatedWittVector

open TauCeti (powRingHom powRingHom_apply powRingHom_finite)

variable {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]

/-- Verschiebung is linear when scalars on the source act through Witt Frobenius. -/
private noncomputable def verschiebungLinear {n : ℕ} (f : B →+* TruncatedWittVector p (n + 1) A) :
    letI := f.toAlgebra
    letI := ((frobenius n).comp f).toAlgebra
    TruncatedWittVector p n A →ₗ[B] TruncatedWittVector p (n + 1) A := by
  letI := f.toAlgebra
  letI := ((frobenius n).comp f).toAlgebra
  exact
    { toFun := verschiebung n
      map_add' := map_add _
      map_smul' := fun b x => by
        simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
          RingHom.id_apply]
        rw [mul_comm, verschiebung_mul_frobenius, mul_comm] }

/-- Finiteness passes from the two ends of the Verschiebung sequence to the middle.
The left term has its scalar action through the length-reducing Frobenius. -/
private theorem finite_of_finite_frobenius_comp {n : ℕ} (f : B →+* TruncatedWittVector p (n + 1) A)
    (hV : ((frobenius n).comp f).Finite) (h₀ : (constantCoeff.comp f).Finite) :
    f.Finite := by
  let _ := f.toAlgebra
  let _ := ((frobenius n).comp f).toAlgebra
  let _ := (constantCoeff.comp f).toAlgebra
  let V := verschiebungLinear f
  let π : TruncatedWittVector p (n + 1) A →ₐ[B] A :=
    { constantCoeff with commutes' := fun b => by simp [RingHom.algebraMap_toAlgebra] }
  have : Module.Finite B (TruncatedWittVector p n A) := hV
  have : Module.Finite B A := h₀
  refine Module.Finite.of_exact (f := V) (g := π.toLinearMap) ?_ constantCoeff_surjective
  intro x
  simp only [AlgHom.toLinearMap_apply, Set.mem_range]
  dsimp [π, V, verschiebungLinear]
  rw [constantCoeff_apply, coeff_zero_eq_zero_iff_exists_verschiebung]

/-- Over a ring killed by `p`, the zeroth coordinate intertwines Witt Frobenius
with the `p`th power map. -/
theorem constantCoeff_comp_frobenius (hp : (p : A) = 0) (n : ℕ) :
    constantCoeff.comp (frobenius (p := p) (R := A) (n + 1)) =
      (powRingHom A p hp).comp constantCoeff := by
  ext x
  simp only [RingHom.comp_apply, constantCoeff_apply, coeff_frobenius_zero,
    hp, zero_mul, add_zero, powRingHom_apply]

/-- Over a ring with finite Frobenius, the zeroth coordinate detects finiteness
of maps into the truncated Witt ring of positive length. -/
theorem finite_iff_finite_constantCoeff_comp {n : ℕ} [NeZero n]
    (f : B →+* TruncatedWittVector p n A) (hp : (p : A) = 0)
    (hF : (powRingHom A p hp).Finite) :
    f.Finite ↔ (constantCoeff.comp f).Finite := by
  refine ⟨fun hf => (RingHom.Finite.of_surjective _ constantCoeff_surjective).comp hf, ?_⟩
  suffices ∀ (m : ℕ) (g : B →+* TruncatedWittVector p (m + 1) A),
      (constantCoeff.comp g).Finite → g.Finite by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => exact this n f
  intro m
  induction m with
  | zero =>
    exact fun g h₀ => finite_of_finite_frobenius_comp g
      (.of_surjective _ fun _ => ⟨0, Subsingleton.elim _ _⟩) h₀
  | succ m ih =>
    intro g h₀
    refine finite_of_finite_frobenius_comp g (ih _ ?_) h₀
    rw [← RingHom.comp_assoc, constantCoeff_comp_frobenius hp, RingHom.comp_assoc]
    exact hF.comp h₀

/-- Over a ring with finite Frobenius, the zeroth coordinate detects finite type
of maps into the truncated Witt ring of positive length. -/
theorem finiteType_iff_finiteType_constantCoeff_comp {n : ℕ} [NeZero n]
    (f : B →+* TruncatedWittVector p n A) (hp : (p : A) = 0)
    (hF : (powRingHom A p hp).Finite) :
    f.FiniteType ↔ (constantCoeff.comp f).FiniteType := by
  refine ⟨fun hf => hf.comp_surjective constantCoeff_surjective, fun h₀ => ?_⟩
  let _ := f.toAlgebra
  let _ := (constantCoeff.comp f).toAlgebra
  -- Lift the generators of a polynomial presentation to arbitrary Witt vectors.
  obtain ⟨m, g, hg⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial''
    (R := B) (S := A)).mp h₀
  choose x hx using fun i : Fin m =>
    constantCoeff_surjective (p := p) (n := n) (g (MvPolynomial.X i))
  let G : MvPolynomial (Fin m) B →ₐ[B] TruncatedWittVector p n A := MvPolynomial.aeval x
  have hG : constantCoeff.comp G.toRingHom = g.toRingHom := by
    apply MvPolynomial.ringHom_ext'
    · simp only [← MvPolynomial.algebraMap_eq, RingHom.comp_assoc, AlgHom.toRingHom_eq_coe,
        AlgHom.comp_algebraMap, RingHom.algebraMap_toAlgebra]
    · intro i
      simp [G, hx]
  -- The lifted map is module-finite since it is surjective on zeroth coordinates.
  have hfin : G.toRingHom.Finite := by
    rw [finite_iff_finite_constantCoeff_comp _ hp hF, hG]
    exact .of_surjective _ hg
  have hcomp : G.toRingHom.comp (algebraMap B _) = f := G.comp_algebraMap
  rw [← hcomp]
  exact hfin.finiteType.comp (RingHom.finiteType_algebraMap.mpr inferInstance)

/-- For a target with finite Frobenius, a coefficient map of positive length
is finite exactly when the underlying ring map is finite. -/
theorem finite_map_iff {n : ℕ} [NeZero n] (f : B →+* A)
    (hp : (p : A) = 0) (hF : (powRingHom A p hp).Finite) :
    (map (p := p) n f).Finite ↔ f.Finite := by
  rw [finite_iff_finite_constantCoeff_comp _ hp hF,
    show constantCoeff.comp (map (p := p) n f) = f.comp constantCoeff from
      RingHom.ext (constantCoeff_map f)]
  exact ⟨.of_comp_finite, fun hf => hf.comp (.of_surjective _ constantCoeff_surjective)⟩

/-- For a target with finite Frobenius, a coefficient map of positive length
is of finite type exactly when the underlying ring map is of finite type. -/
theorem finiteType_map_iff {n : ℕ} [NeZero n] (f : B →+* A)
    (hp : (p : A) = 0) (hF : (powRingHom A p hp).Finite) :
    (map (p := p) n f).FiniteType ↔ f.FiniteType := by
  rw [finiteType_iff_finiteType_constantCoeff_comp _ hp hF,
    show constantCoeff.comp (map (p := p) n f) = f.comp constantCoeff from
      RingHom.ext (constantCoeff_map f)]
  exact ⟨.of_comp_finiteType, fun hf => hf.comp (.of_surjective _ constantCoeff_surjective)⟩

/-- Truncated Witt vectors preserve finite type over a perfect base of characteristic
`p`. This includes the zero algebra, as needed for sections over empty opens. -/
theorem finiteType_map [CharP B p] [PerfectRing B p] (n : ℕ) (f : B →+* A)
    (hf : f.FiniteType) : (map (p := p) n f).FiniteType := by
  cases n with
  | zero => exact .of_surjective _ fun _ => ⟨0, Subsingleton.elim _ _⟩
  | succ n =>
    have hp : (p : A) = 0 := by rw [← map_natCast f, CharP.cast_eq_zero B p, map_zero]
    exact (finiteType_map_iff f hp (powRingHom_finite hp f hf)).mpr hf

/-- If `p` vanishes in `A` and Frobenius on `A` is finite, then the length-reducing
Witt Frobenius is finite at every length. -/
theorem finite_frobenius (hp : (p : A) = 0) (hF : (powRingHom A p hp).Finite) (n : ℕ) :
    (frobenius (p := p) (R := A) n).Finite := by
  cases n with
  | zero => exact .of_surjective _ fun _ => ⟨0, Subsingleton.elim _ _⟩
  | succ n =>
    rw [finite_iff_finite_constantCoeff_comp _ hp hF, constantCoeff_comp_frobenius hp]
    exact hF.comp (.of_surjective _ constantCoeff_surjective)

/-- Truncated Witt vectors over a Noetherian ring killed by `p` with finite Frobenius
form a Noetherian ring. -/
theorem isNoetherianRing [IsNoetherianRing A] (hp : (p : A) = 0)
    (hF : (powRingHom A p hp).Finite) (n : ℕ) : IsNoetherianRing (TruncatedWittVector p n A) := by
  cases n with
  | zero => infer_instance
  | succ n =>
    let W := TruncatedWittVector p (n + 1) A
    have hker : (RingHom.ker (constantCoeff : W →+* A)).FG := by
      let _ := (frobenius (p := p) (R := A) n).toAlgebra
      have : Module.Finite W (TruncatedWittVector p n A) := finite_frobenius hp hF n
      have hr : (verschiebungLinear (RingHom.id W)).range = RingHom.ker constantCoeff := by
        ext x
        rw [LinearMap.mem_range, RingHom.mem_ker, constantCoeff_apply]
        exact coeff_zero_eq_zero_iff_exists_verschiebung.symm
      rw [← hr]
      exact Submodule.fg_range _
    -- Every prime contains p, hence also every Verschiebung since V(x)² = p V(x²).
    apply IsNoetherianRing.of_prime
    intro I hI
    have hpI : (p : W) ∈ I := by
      apply hI.mem_of_pow_mem (n + 1)
      let g := map (p := p) (n + 1) (ZMod.castHom (ringChar.dvd hp) A)
      rw [← Nat.cast_pow, ← map_natCast g, CharP.cast_eq_zero, map_zero]
      exact I.zero_mem
    have hle : RingHom.ker (constantCoeff : W →+* A) ≤ I := by
      intro x hx
      rw [RingHom.mem_ker, constantCoeff_apply, coeff_zero_eq_zero_iff_exists_verschiebung] at hx
      obtain ⟨y, rfl⟩ := hx
      obtain ⟨z, rfl⟩ := WittVector.truncate_surjective p n A y
      apply hI.mem_of_pow_mem 2
      rw [pow_two, verschiebung_wittVector_truncate, ← map_mul]
      rw [WittVector.verschiebung_mul_verschiebung, map_mul, map_natCast]
      exact I.mul_mem_right _ hpI
    exact Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective
      (Ideal.fg_of_isNoetherianRing _) (by rw [inf_eq_right.mpr hle]; exact hker)
      constantCoeff_surjective

end TruncatedWittVector
