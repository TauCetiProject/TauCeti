/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Smooth.AdicCompletion
public import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.AdicCompletion.Bijective

/-!
# Lifting formally smooth algebras to Witt vectors

Let `p` be a prime, `W` a commutative ring, `T` a formally smooth `W`-algebra, and `B` a perfect
ring of characteristic `p`. Whenever `T →ₐ[W] B` is surjective with kernel `(p)` and `W` acts on
`W(B)` compatibly with `WittVector.constantCoeff`, formal smoothness lifts `T →ₐ[W] B` across the
`(p)`-adically complete surjection `W(B) → B` to a `W`-algebra homomorphism `k : T →ₐ[W] W(B)`.
Because `W(B)` is `p`-torsion-free with `ker constantCoeff = (p)`, any such lift `k` induces a
bijection on `p`-adic completions (`AdicCompletion.map (Ideal.span {(p : W)}) k.toLinearMap`).

In particular, for a perfect ring `A` of characteristic `p`, an additive commutative monoid `G`,
and a formally smooth `W(A)[G]`-algebra `T` whose reduction `B = A[G] ⊗_{W(A)[G]} T` is perfect of
characteristic `p`, equipping `W(B)` with the `W(A)[G]`-algebra structure sending monoid elements to
Teichmüller lifts produces a `W(A)`-algebra homomorphism `k : T →ₐ[W(A)] W(B)` lifting `t ↦ 1 ⊗ₜ t`
that is bijective on `p`-adic completions. This is the Witt-vector lifting step used in the
crystalline comparison for étale algebras over monoid algebras (e.g. `O_C[G]`).

## Main results

* `TauCeti.WittVector.bijective_adicCompletion_map_of_constantCoeff_comp`: an `R`-algebra map
  `k : T →ₐ[R] W(B)` into the Witt vectors of a perfect ring `B` of characteristic `p` is bijective
  on `p`-adic completions whenever `constantCoeff ∘ k` is surjective with kernel `(p)`.
* `TauCeti.WittVector.exists_algHom_bijective_adicCompletion_of_formallySmooth`: lifts a surjective
  `W`-algebra map `q : T →ₐ[W] B` with kernel `(p)` from a formally smooth `W`-algebra `T` to
  `k : T →ₐ[W] W(B)` bijective on `p`-adic completions.
* `TauCeti.WittVector.surjective_and_ker_includeRight_of_ker_algebraMap`: if `W → S` is surjective
  with kernel `(n)`, then `includeRight : T →ₐ[W] S ⊗[W] T` is surjective with kernel `(n)`.
* `TauCeti.WittVector.surjective_and_ker_addMonoidAlgebra_of_constantCoeff`: a ring map
  `W(A)[G] →+* A[G]` acting coefficientwise by `WittVector.constantCoeff` is surjective with kernel
  `(p)`.
* `TauCeti.WittVector.monoidAlgebraToWittVector`,
  `TauCeti.WittVector.constantCoeff_monoidAlgebraToWittVector`: the canonical ring homomorphism
  `W(A)[G] →+* W(B)` attached to `A[G] →+* B` via Teichmüller lifts, and its compatibility with
  `WittVector.constantCoeff`.
* `TauCeti.WittVector.exists_algHom_monoidAlgebra_bijective_adicCompletion`: lifts a formally
  smooth `W(A)[G]`-algebra `T` with perfect reduction `B = A[G] ⊗_{W(A)[G]} T` to a
  `W(A)`-algebra map `k : T →ₐ[W(A)] W(B)` lifting `t ↦ 1 ⊗ₜ t` and bijective on `p`-adic
  completions.

## References

* Adapted from `grh-lean`, `src/Lib/PadicComparison/Crystalline/ComparisonMap.lean`
  (`New.Variety.isCompletionBijective_witt_tensor`,
  `New.Variety.exists_isCompletionBijective_witt_tensor`) at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Ideal TensorProduct WittVector

namespace TauCeti.WittVector

/-- If `k : T →ₐ[R] W(B)` into the Witt vectors of a perfect ring `B` of characteristic `p` has
`constantCoeff ∘ k` surjective with kernel `(p)`, then `k` induces a bijection on `p`-adic
completions. -/
theorem bijective_adicCompletion_map_of_constantCoeff_comp {p : ℕ} [Fact p.Prime]
    {R T B : Type*} [CommRing R] [CommRing T] [Algebra R T]
    [CommRing B] [CharP B p] [PerfectRing B p] [Algebra R (WittVector p B)]
    (k : T →ₐ[R] WittVector p B)
    (h_surj : Function.Surjective (WittVector.constantCoeff.comp k.toRingHom))
    (h_ker : RingHom.ker (WittVector.constantCoeff.comp k.toRingHom) = Ideal.span {(p : T)}) :
    Function.Bijective (AdicCompletion.map (Ideal.span {(p : R)}) k.toLinearMap) := by
  have h_ker_witt : RingHom.ker (WittVector.constantCoeff : WittVector p B →+* B) =
      Ideal.span {(p : WittVector p B)} := by
    ext x
    rw [RingHom.mem_ker, ← pow_one (p : WittVector p B),
      WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]
    simp
  rw [AdicCompletion.map_bijective_iff]
  refine ⟨fun y ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨t, ht⟩ := h_surj (y.coeff 0)
    refine ⟨t, ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hmem : k t - y ∈ Ideal.span {(p : WittVector p B)} := by
      rw [← h_ker_witt, RingHom.mem_ker, map_sub, sub_eq_zero]
      exact ht
    simpa [Ideal.smul_top_eq_map, Ideal.map_span] using hmem
  · induction n with
    | zero =>
      intro t _
      rw [pow_zero, Ideal.one_eq_top, Ideal.smul_top_eq_map, Ideal.map_top]
      exact Submodule.mem_top
    | succ n ih =>
      intro t ht
      have ht_dvd : (p : WittVector p B) ^ (n + 1) ∣ k t := by
        simpa [Ideal.smul_top_eq_map, Ideal.map_pow, Ideal.map_span, Ideal.span_singleton_pow,
          Ideal.mem_span_singleton] using ht
      have hp_dvd : (p : WittVector p B) ∣ k t := (dvd_pow_self _ (Nat.succ_ne_zero n)).trans ht_dvd
      have ht_mem : t ∈ Ideal.span {(p : T)} := by
        rw [← h_ker, RingHom.mem_ker, RingHom.comp_apply]
        exact RingHom.mem_ker.mp (h_ker_witt ▸ Ideal.mem_span_singleton.mpr hp_dvd)
      obtain ⟨t', rfl⟩ := Ideal.mem_span_singleton.mp ht_mem
      obtain ⟨z, hz⟩ := ht_dvd
      have hkt' : k t' = (p : WittVector p B) ^ n * z := by
        have hmul : (k t' - (p : WittVector p B) ^ n * z) * (p : WittVector p B) = 0 := by
          rw [sub_mul, ← map_natCast k p, ← map_mul, mul_comm t', hz, map_natCast, pow_succ']
          ring
        exact sub_eq_zero.mp (WittVector.eq_zero_of_p_mul_eq_zero _ hmul)
      have ht'_mem : t' ∈ (Ideal.span {(p : R)} ^ n • ⊤ : Submodule R T) := ih <| by
        simpa [Submodule.mem_comap, Ideal.smul_top_eq_map, Ideal.map_pow, Ideal.map_span,
          Ideal.span_singleton_pow, Ideal.mem_span_singleton] using Dvd.intro z hkt'.symm
      rw [pow_succ', mul_smul]
      simpa [Algebra.smul_def] using
        Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (p : R)) ht'_mem

/-- A surjective `W`-algebra map `q : T →ₐ[W] B` with kernel `(p)` from a formally smooth
`W`-algebra `T` to a perfect ring `B` of characteristic `p` lifts to a `W`-algebra map
`k : T →ₐ[W] W(B)` that is bijective on `p`-adic completions. -/
theorem exists_algHom_bijective_adicCompletion_of_formallySmooth {p : ℕ} [Fact p.Prime]
    {W T B : Type*} [CommRing W] [CommRing T] [Algebra W T] [Algebra.FormallySmooth W T]
    [CommRing B] [CharP B p] [PerfectRing B p]
    [Algebra W (WittVector p B)] [Algebra W B]
    (h_comm : ∀ w : W, WittVector.constantCoeff (algebraMap W (WittVector p B) w) =
      algebraMap W B w)
    (q : T →ₐ[W] B) (hq_surj : Function.Surjective q)
    (hq_ker : RingHom.ker q.toRingHom = Ideal.span {(p : T)}) :
    ∃ k : T →ₐ[W] WittVector p B,
      (∀ t : T, WittVector.constantCoeff (k t) = q t) ∧
      Function.Bijective (AdicCompletion.map (Ideal.span {(p : W)}) k.toLinearMap) := by
  let coeff₀ : WittVector p B →ₐ[W] B :=
    { toRingHom := WittVector.constantCoeff, commutes' := h_comm }
  have h_ker : RingHom.ker coeff₀ = Ideal.span {(p : WittVector p B)} := by
    ext x
    rw [RingHom.mem_ker, ← pow_one (p : WittVector p B),
      WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]
    simp [coeff₀]
  have : IsAdicComplete (RingHom.ker coeff₀) (WittVector p B) := by
    rw [h_ker]
    infer_instance
  let e : (WittVector p B ⧸ RingHom.ker coeff₀) ≃ₐ[W] B :=
    Ideal.quotientKerAlgEquivOfSurjective (f := coeff₀) (WittVector.constantCoeff_surjective p)
  obtain ⟨k, hk⟩ :=
    Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (e.symm.toAlgHom.comp q)
  have hk_coeff : ∀ t : T, WittVector.constantCoeff (k t) = q t := fun t ↦
    e.eq_symm_apply.mp (AlgHom.congr_fun hk t)
  have h_comp : WittVector.constantCoeff.comp k.toRingHom = q.toRingHom :=
    RingHom.ext hk_coeff
  exact ⟨k, hk_coeff, bijective_adicCompletion_map_of_constantCoeff_comp k
    (h_comp ▸ hq_surj) (h_comp ▸ hq_ker)⟩

/-- If `algebraMap W S` is surjective with kernel `(n)`, then `includeRight : T →ₐ[W] S ⊗[W] T` is
surjective with kernel `(n)`. -/
theorem surjective_and_ker_includeRight_of_ker_algebraMap {n : ℕ}
    {W S T : Type*} [CommRing W] [CommRing S] [CommRing T] [Algebra W S] [Algebra W T]
    (h_surj : Function.Surjective (algebraMap W S))
    (h_ker : RingHom.ker (algebraMap W S) = Ideal.span {(n : W)}) :
    Function.Surjective (Algebra.TensorProduct.includeRight (R := W) (A := S) (B := T)) ∧
      RingHom.ker (Algebra.TensorProduct.includeRight (R := W) (A := S) (B := T)).toRingHom =
        Ideal.span {(n : T)} := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · induction x with
    | tmul s t =>
      obtain ⟨w, rfl⟩ := h_surj s
      exact ⟨w • t, by rw [Algebra.TensorProduct.includeRight_apply, ← smul_tmul,
        Algebra.algebraMap_eq_smul_one]⟩
    | add x y hx hy =>
      obtain ⟨tx, rfl⟩ := hx
      obtain ⟨ty, rfl⟩ := hy
      exact ⟨tx + ty, map_add _ tx ty⟩
  · ext t
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply]
    refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · let e : (W ⧸ Ideal.span {(n : W)}) ≃ₐ[W] S :=
        (Ideal.quotientEquivAlgOfEq W h_ker.symm).trans
          (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId W S) h_surj)
      let liftW : W ⧸ Ideal.span {(n : W)} →+* T ⧸ Ideal.span {(n : T)} :=
        Ideal.Quotient.lift (Ideal.span {(n : W)})
          ((Ideal.Quotient.mk (Ideal.span {(n : T)})).comp (algebraMap W T)) fun w hw ↦ by
            obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hw
            exact Ideal.Quotient.eq_zero_iff_mem.mpr
              (Ideal.mem_span_singleton.mpr ⟨algebraMap W T u, by simp [map_mul]⟩)
      let φ : S ⊗[W] T →ₗ[W] T ⧸ Ideal.span {(n : T)} :=
        TensorProduct.lift (LinearMap.mk₂ W
          (fun s t ↦ liftW (e.symm s) * Ideal.Quotient.mk (Ideal.span {(n : T)}) t)
          (fun _ _ _ ↦ by simp [add_mul])
          (fun w s t ↦ by
            simp only [Algebra.smul_def, ← mul_assoc]
            congr 1; rw [map_mul, e.symm.commutes, map_mul]; rfl)
          (fun _ _ _ ↦ by simp [mul_add])
          (fun w s t ↦ by
            simp only [Algebra.smul_def, map_mul,
              IsScalarTower.algebraMap_apply W T (T ⧸ Ideal.span {(n : T)}),
              Ideal.Quotient.algebraMap_eq]
            ring))
      exact Ideal.Quotient.eq_zero_iff_mem.mp <| by
        simpa [φ, liftW, e] using congrArg φ ht
    · obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp ht
      have hn : (n : S) = 0 := by
        rw [← map_natCast (algebraMap W S)]
        exact RingHom.mem_ker.mp (h_ker ▸ Ideal.mem_span_singleton_self (n : W))
      have hnu : (n : T) * u = (n : W) • u := by rw [Algebra.smul_def, map_natCast]
      rw [hnu, ← smul_tmul, Algebra.smul_def, map_natCast, hn, zero_mul, zero_tmul]

/-- A ring homomorphism `W(A)[G] →+* A[G]` acting coefficientwise by `WittVector.constantCoeff`
(for `A` perfect of characteristic `p`) is surjective with kernel `(p)`. -/
theorem surjective_and_ker_addMonoidAlgebra_of_constantCoeff {p : ℕ} [Fact p.Prime]
    {A G : Type*} [CommRing A] [CharP A p] [PerfectRing A p] [AddCommMonoid G]
    (f : AddMonoidAlgebra (WittVector p A) G →+* AddMonoidAlgebra A G)
    (hf : ∀ (x : AddMonoidAlgebra (WittVector p A) G) (g : G),
      (f x).coeff g = WittVector.constantCoeff (x.coeff g)) :
    Function.Surjective f ∧
      RingHom.ker f = Ideal.span {(p : AddMonoidAlgebra (WittVector p A) G)} := by
  refine ⟨fun y ↦ ⟨AddMonoidAlgebra.ofCoeff (y.coeff.mapRange (WittVector.teichmuller p)
    (by simp)), AddMonoidAlgebra.coeffEquiv.injective (Finsupp.ext fun g ↦ by simp [hf])⟩, ?_⟩
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hcoeff (g : G) : ∃ z : WittVector p A, (p : WittVector p A) * z = x.coeff g := by
      have h0 : (x.coeff g).coeff 0 = 0 := by
        simpa [hf] using congrArg (fun u : AddMonoidAlgebra A G ↦ u.coeff g) hx
      have hmem : x.coeff g ∈ Ideal.span {(p : WittVector p A)} := by
        rw [← pow_one (p : WittVector p A), WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]
        intro i hi
        simpa [Nat.lt_one_iff.mp hi] using h0
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hmem
      exact ⟨z, hz.symm⟩
    choose z hz using hcoeff
    let y : AddMonoidAlgebra (WittVector p A) G :=
      AddMonoidAlgebra.ofCoeff (Finsupp.onFinset x.coeff.support z fun g hg ↦ by
        by_contra hnot
        exact hg (WittVector.eq_zero_of_p_mul_eq_zero _
          (by rw [mul_comm, hz g, Finsupp.notMem_support_iff.mp hnot])))
    refine ⟨y, AddMonoidAlgebra.coeffEquiv.injective (Finsupp.ext fun g ↦ ?_)⟩
    have hmul : ((p : AddMonoidAlgebra (WittVector p A) G) * y).coeff = p • y.coeff := by
      rw [← nsmul_eq_mul]
      exact map_nsmul AddMonoidAlgebra.coeffAddEquiv p y
    simp only [AddMonoidAlgebra.coeffEquiv_apply, hmul, Finsupp.smul_apply, nsmul_eq_mul]
    simpa [y] using (hz g).symm
  · rintro ⟨z, rfl⟩
    refine AddMonoidAlgebra.coeffEquiv.injective (Finsupp.ext fun g ↦ ?_)
    have hmul : (f ((p : AddMonoidAlgebra (WittVector p A) G) * z)).coeff = p • (f z).coeff := by
      rw [map_mul, map_natCast, ← nsmul_eq_mul]
      exact map_nsmul AddMonoidAlgebra.coeffAddEquiv p (f z)
    simp only [AddMonoidAlgebra.coeffEquiv_apply, hmul, Finsupp.smul_apply, nsmul_eq_mul,
      CharP.cast_eq_zero, zero_mul]
    rfl

/-- The canonical ring homomorphism `W(A)[G] →+* W(B)` attached to a ring homomorphism
`f : A[G] →+* B`, sending `a` to `W(f ∘ single 0) a` and `g ∈ G` to the Teichmüller lift
`[f (single g 1)]`. -/
noncomputable def monoidAlgebraToWittVector {p : ℕ} [Fact p.Prime] {A G B : Type*}
    [CommRing A] [AddCommMonoid G] [CommRing B] (f : AddMonoidAlgebra A G →+* B) :
    AddMonoidAlgebra (WittVector p A) G →+* WittVector p B :=
  AddMonoidAlgebra.liftNCRingHom
    (WittVector.map (f.comp AddMonoidAlgebra.singleZeroRingHom))
    ((WittVector.teichmuller p).comp (f.toMonoidHom.comp (AddMonoidAlgebra.of A G)))
    fun _ _ ↦ Commute.all _ _

/-- Composing `monoidAlgebraToWittVector f` with `WittVector.constantCoeff` agrees with reducing
coefficients via `constantCoeff` and then applying `f`. -/
theorem constantCoeff_monoidAlgebraToWittVector {p : ℕ} [Fact p.Prime] {A G B : Type*}
    [CommRing A] [AddCommMonoid G] [CommRing B] (f : AddMonoidAlgebra A G →+* B)
    (q : AddMonoidAlgebra (WittVector p A) G →+* AddMonoidAlgebra A G)
    (hq : ∀ (x : AddMonoidAlgebra (WittVector p A) G) (g : G),
      (q x).coeff g = WittVector.constantCoeff (x.coeff g))
    (w : AddMonoidAlgebra (WittVector p A) G) :
    WittVector.constantCoeff (monoidAlgebraToWittVector f w) = f (q w) := by
  classical
  have h_eq : WittVector.constantCoeff.comp (monoidAlgebraToWittVector f) = f.comp q := by
    apply AddMonoidAlgebra.ringHom_ext'
    · ext a
      have h0 : AddMonoidAlgebra.singleZeroRingHom a = AddMonoidAlgebra.single (0 : G) a := rfl
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, h0,
        monoidAlgebraToWittVector, AddMonoidAlgebra.liftNCRingHom_single, ofAdd_zero, map_one,
        mul_one, WittVector.constantCoeff_apply, WittVector.map_coeff, RingHom.comp_apply]
      congr 1
      refine AddMonoidAlgebra.coeffEquiv.injective (Finsupp.ext fun g ↦ ?_)
      rw [AddMonoidAlgebra.coeffEquiv_apply, AddMonoidAlgebra.coeffEquiv_apply, hq]
      simp only [AddMonoidAlgebra.singleZeroRingHom_apply, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      split_ifs with h <;> simp [h]
    · refine MonoidHom.ext fun g ↦ ?_
      have hq_single :
          q (AddMonoidAlgebra.single g.toAdd 1) = AddMonoidAlgebra.single g.toAdd 1 := by
        refine AddMonoidAlgebra.coeffEquiv.injective (Finsupp.ext fun g' ↦ ?_)
        rw [AddMonoidAlgebra.coeffEquiv_apply, AddMonoidAlgebra.coeffEquiv_apply, hq]
        simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs <;> simp
      calc
        _ = WittVector.constantCoeff
              (monoidAlgebraToWittVector f (AddMonoidAlgebra.single g.toAdd 1)) := rfl
        _ = f (AddMonoidAlgebra.single g.toAdd 1) := by
          rw [monoidAlgebraToWittVector, AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
          simp [AddMonoidAlgebra.of_apply]
        _ = _ := by
          rw [← hq_single]
          rfl
  exact RingHom.congr_fun h_eq w

/-- Let `A` be a perfect ring of characteristic `p`, `G` an additive commutative monoid, and `T` a
formally smooth `W(A)[G]`-algebra whose reduction `B = A[G] ⊗_{W(A)[G]} T` is perfect of
characteristic `p`. Then there exists a `W(A)`-algebra homomorphism `k : T →ₐ[W(A)] W(B)` lifting
`t ↦ 1 ⊗ₜ t` that is bijective on `p`-adic completions. -/
theorem exists_algHom_monoidAlgebra_bijective_adicCompletion {p : ℕ} [Fact p.Prime]
    {A G T : Type*} [CommRing A] [CharP A p] [PerfectRing A p] [AddCommMonoid G]
    [CommRing T] [Algebra (AddMonoidAlgebra (WittVector p A) G) T]
    [Algebra (WittVector p A) T]
    [IsScalarTower (WittVector p A) (AddMonoidAlgebra (WittVector p A) G) T]
    [Algebra.FormallySmooth (AddMonoidAlgebra (WittVector p A) G) T]
    [Algebra (AddMonoidAlgebra (WittVector p A) G) (AddMonoidAlgebra A G)]
    (hAG : ∀ (f : AddMonoidAlgebra (WittVector p A) G) (g : G),
      (algebraMap (AddMonoidAlgebra (WittVector p A) G) (AddMonoidAlgebra A G) f).coeff g =
        WittVector.constantCoeff (f.coeff g))
    [CharP (AddMonoidAlgebra A G ⊗[AddMonoidAlgebra (WittVector p A) G] T) p]
    [PerfectRing (AddMonoidAlgebra A G ⊗[AddMonoidAlgebra (WittVector p A) G] T) p]
    [Algebra (WittVector p A)
      (WittVector p (AddMonoidAlgebra A G ⊗[AddMonoidAlgebra (WittVector p A) G] T))]
    (hw : ∀ a : WittVector p A,
      algebraMap (WittVector p A)
        (WittVector p (AddMonoidAlgebra A G ⊗[AddMonoidAlgebra (WittVector p A) G] T)) a =
      WittVector.map
        (Algebra.TensorProduct.includeLeftRingHom.comp AddMonoidAlgebra.singleZeroRingHom) a) :
    ∃ k : T →ₐ[WittVector p A]
        WittVector p (AddMonoidAlgebra A G ⊗[AddMonoidAlgebra (WittVector p A) G] T),
      (∀ t : T, WittVector.constantCoeff (k t) = (1 ⊗ₜ t :
        AddMonoidAlgebra A G ⊗[AddMonoidAlgebra (WittVector p A) G] T)) ∧
      Function.Bijective
        (AdicCompletion.map (Ideal.span {(p : WittVector p A)}) k.toLinearMap) := by
  let W := AddMonoidAlgebra (WittVector p A) G
  let B := AddMonoidAlgebra A G ⊗[W] T
  let _ : Algebra W (WittVector p B) :=
    (monoidAlgebraToWittVector (Algebra.TensorProduct.includeLeftRingHom
      (R := W) (A := AddMonoidAlgebra A G) (B := T))).toAlgebra
  have h_comm : ∀ w : W, WittVector.constantCoeff (algebraMap W (WittVector p B) w) =
      algebraMap W B w :=
    constantCoeff_monoidAlgebraToWittVector _ (algebraMap W (AddMonoidAlgebra A G)) hAG
  obtain ⟨h_surj_AG, h_ker_AG⟩ :=
    surjective_and_ker_addMonoidAlgebra_of_constantCoeff (algebraMap W (AddMonoidAlgebra A G)) hAG
  obtain ⟨hq_surj, hq_ker⟩ :=
    surjective_and_ker_includeRight_of_ker_algebraMap (T := T) h_surj_AG h_ker_AG
  obtain ⟨k, hk_coeff, _⟩ := exists_algHom_bijective_adicCompletion_of_formallySmooth
    h_comm (Algebra.TensorProduct.includeRight (R := W) (A := AddMonoidAlgebra A G) (B := T))
    hq_surj hq_ker
  let k' : T →ₐ[WittVector p A] WittVector p B :=
    { toRingHom := k.toRingHom
      commutes' a := by
        rw [AlgHom.toRingHom_eq_coe, RingHom.toFun_eq_coe, RingHom.coe_coe,
          IsScalarTower.algebraMap_apply (WittVector p A) W T, k.commutes, hw]
        have ha : algebraMap (WittVector p A) W a = AddMonoidAlgebra.single 0 a := rfl
        rw [ha, RingHom.algebraMap_toAlgebra, monoidAlgebraToWittVector]
        exact (AddMonoidAlgebra.liftNCRingHom_single ..).trans (by
          rw [ofAdd_zero, map_one, mul_one]) }
  have h_comp : WittVector.constantCoeff.comp k'.toRingHom =
      (Algebra.TensorProduct.includeRight (R := W) (A := AddMonoidAlgebra A G)
        (B := T)).toRingHom :=
    RingHom.ext hk_coeff
  exact ⟨k', hk_coeff, bijective_adicCompletion_map_of_constantCoeff_comp k'
    (h_comp ▸ hq_surj) (h_comp ▸ hq_ker)⟩

end TauCeti.WittVector
