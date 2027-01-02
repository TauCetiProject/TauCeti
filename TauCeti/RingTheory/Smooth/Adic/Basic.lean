/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.RingHom
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic

import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.RingTheory.Ideal.Quotient.Ker.Equiv
import TauCeti.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Formal smoothness for an adic topology over a discrete base

For a discrete ring `R` and an `R`-algebra `B` with its `M`-adic topology, test formal
smoothness by lifting maps to discrete algebras across square-zero ideals. Continuity
into a discrete ring means that the kernel contains a power of `M`. In particular,
for an extension of discrete valuation rings take `M` to be the maximal ideal upstairs.

The passage to nilpotent ideals follows the induction in `Algebra.FormallySmooth.exists_lift`.
A polynomial presentation of the image removes the universe restriction on test rings.

`AdicFormallySmooth.lift_adic` extends the lifting property to a complete adic test ring
`C` and a closed ideal `J` with a power in the ideal of definition `I`. At each step we
lift a pair of maps, retaining both the last approximation and the prescribed reduction
modulo `J`. This gives a single tower indexed by the powers of `I`.

## References

* [Stacks Project, Section 07EA](https://stacks.math.columbia.edu/tag/07EA).
-/

public section

universe u v

namespace TauCeti.Algebra

open _root_.Ideal.Quotient RingHom

variable (R : Type u) {B : Type v} [CommRing R] [CommRing B] [Algebra R B] (M : Ideal B)

/-- Formal smoothness of the `M`-adic algebra `B` over the discrete ring `R`.
Every continuous map to a discrete algebra modulo a square-zero ideal admits a
continuous lift. -/
@[stacks 07EA "Definition 07EB for an adic algebra over a discrete base"]
def AdicFormallySmooth : Prop :=
  ∀ ⦃C : Type max u v⦄ [CommRing C] [Algebra R C] (J : Ideal C), J ^ 2 = ⊥ →
    ∀ f : B →ₐ[R] C ⧸ J, (∃ n : ℕ, M ^ n ≤ ker f.toRingHom) →
      ∃ g : B →ₐ[R] C, (∃ n : ℕ, M ^ n ≤ ker g.toRingHom) ∧ (mkₐ R J).comp g = f

variable {R M}

/-- The square-zero test for adic formal smoothness in terms of kernels. -/
theorem adicFormallySmooth_def : AdicFormallySmooth R M ↔
    ∀ ⦃C : Type max u v⦄ [CommRing C] [Algebra R C] (J : Ideal C), J ^ 2 = ⊥ →
      ∀ f : B →ₐ[R] C ⧸ J, (∃ n : ℕ, M ^ n ≤ ker f.toRingHom) →
        ∃ g : B →ₐ[R] C, (∃ n : ℕ, M ^ n ≤ ker g.toRingHom) ∧ (mkₐ R J).comp g = f :=
  Iff.rfl

namespace AdicFormallySmooth

private theorem exists_lift_small (h : AdicFormallySmooth R M) {C : Type max u v}
    [CommRing C] (J : Ideal C) (hJ : IsNilpotent J) :
    ∀ [Algebra R C] (f : B →ₐ[R] C ⧸ J), (∃ n : ℕ, M ^ n ≤ ker f.toRingHom) →
      ∃ g : B →ₐ[R] C, (∃ n : ℕ, M ^ n ≤ ker g.toRingHom) ∧ (mkₐ R J).comp g = f := by
  apply Ideal.IsNilpotent.induction_on (S := C) J hJ
  · exact fun _ _ I hI _ ↦ h I hI
  · intro D _ I K hIK hi hk _ f hf
    let e := DoubleQuot.quotQuotEquivQuotOfLEₐ R hIK
    obtain ⟨n, hn⟩ := hf
    obtain ⟨g, hg, he⟩ := hk (e.symm.toAlgHom.comp f)
      ⟨n, hn.trans_eq (ker_equiv_comp f.toRingHom e.symm.toRingEquiv).symm⟩
    obtain ⟨l, hl, rfl⟩ := hi g hg
    refine ⟨l, hl, ?_⟩
    apply_fun e.toAlgHom.comp at he
    simp only [← AlgHom.comp_assoc, AlgEquiv.comp_symm, AlgHom.id_comp] at he
    rw [← he, DoubleQuot.quotQuotEquivQuotOfLEₐ_comp_mkₐ, factorₐ_comp_mk]

variable {C D : Type*} [CommRing C] [Algebra R C] [CommRing D] [Algebra R D]

/-- A continuous map into a discrete algebra lifts along any homomorphism with nilpotent
kernel whose image contains the image of the given map. The test algebras may belong
to arbitrary universes. -/
theorem exists_lift_of_range_le (h : AdicFormallySmooth R M) (p : C →ₐ[R] D)
    (hp : IsNilpotent (ker p.toRingHom)) (f : B →ₐ[R] D) (hr : f.range ≤ p.range)
    (hf : ∃ n : ℕ, M ^ n ≤ ker f.toRingHom) :
    ∃ g : B →ₐ[R] C, (∃ n : ℕ, M ^ n ≤ ker g.toRingHom) ∧ p.comp g = f := by
  -- Lift the values of f to C, then evaluate polynomials in these lifts. Modulo K
  -- this presents a subalgebra of D containing the image of f.
  choose r hr using fun x ↦ (hr (f.mem_range_self x) : ∃ y, p y = f x)
  let a : MvPolynomial B R →ₐ[R] C := MvPolynomial.aeval r
  let q := p.comp a
  let K := ker (q : MvPolynomial B R →+* D)
  let e : (MvPolynomial B R ⧸ K) ≃ₐ[R] q.range := Ideal.quotientKerEquivRange q
  let t := f.codRestrict q.range fun x ↦ ⟨MvPolynomial.X x, by simpa [q, a] using hr x⟩
  let b : B →ₐ[R] MvPolynomial B R ⧸ K := e.symm.toAlgHom.comp t
  obtain ⟨n, hn⟩ := hf
  have hval : q.range.val.comp t = f := AlgHom.val_comp_codRestrict ..
  have ht : ker f.toRingHom = ker t.toRingHom := by
    rw [← hval, AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom]
    exact ker_comp_of_injective _ (f := q.range.val.toRingHom) Subtype.val_injective
  have hb : M ^ n ≤ ker b.toRingHom :=
    (hn.trans_eq ht).trans_eq (ker_equiv_comp t.toRingHom e.symm.toRingEquiv).symm
  -- Modulo the kernel of evaluation, K becomes a nilpotent ideal.
  let L := ker a.toRingHom
  have hKL : L ≤ K := (Ideal.ker_le_comap a.toRingHom).trans_eq
    (comap_ker p.toRingHom a.toRingHom)
  let d : ((MvPolynomial B R ⧸ L) ⧸ K.map (mk L)) ≃ₐ[R] MvPolynomial B R ⧸ K :=
    DoubleQuot.quotQuotEquivQuotOfLEₐ R hKL
  obtain ⟨k, hk⟩ := hp
  have hnil := Ideal.isNilpotent_map_mk_comap_pow a.toRingHom (ker p.toRingHom) k
  rw [hk, Ideal.zero_eq_bot, ← ker_eq_comap_bot, comap_ker] at hnil
  obtain ⟨g, ⟨m, hm⟩, hg⟩ := h.exists_lift_small (K.map (mk L)) hnil (d.symm.toAlgHom.comp b)
    ⟨n, hb.trans_eq (ker_equiv_comp b.toRingHom d.symm.toRingEquiv).symm⟩
  let l := liftₐ L a fun _ hx ↦ mem_ker.mp hx
  refine ⟨l.comp g, ⟨m, hm.trans ((Ideal.ker_le_comap g.toRingHom).trans_eq
    (comap_ker l.toRingHom g.toRingHom))⟩, ?_⟩
  have he : (factorₐ R hKL).comp g = b := by
    rw [← DoubleQuot.quotQuotEquivQuotOfLEₐ_comp_mkₐ, AlgHom.comp_assoc, hg,
      ← AlgHom.comp_assoc, AlgEquiv.comp_symm, AlgHom.id_comp]
  -- On polynomial representatives the first isomorphism theorem acts by q.
  have hq : p.comp l = (q.range.val.comp e.toAlgHom).comp (factorₐ R hKL) := by
    apply Ideal.Quotient.algHom_ext
    have he' : e.toAlgHom.comp (mkₐ R K) = q.rangeRestrict :=
      AlgHom.ext fun x ↦ TauCeti.Ideal.quotientKerEquivRange_apply_mk q x
    simpa only [l, AlgHom.comp_assoc, liftₐ_comp, factorₐ_comp_mk, he'] using
      (AlgHom.val_comp_rangeRestrict q).symm
  rw [← AlgHom.comp_assoc, hq, AlgHom.comp_assoc, he]
  have heb : e.toAlgHom.comp b = t := by
    simp only [b, ← AlgHom.comp_assoc, AlgEquiv.comp_symm, AlgHom.id_comp]
  rw [AlgHom.comp_assoc, heb, hval]

/-- The discrete lifting property holds for arbitrary nilpotent ideals, with no
universe bound on the test algebra. -/
theorem exists_lift (h : AdicFormallySmooth R M) (J : Ideal C) (hJ : IsNilpotent J)
    (f : B →ₐ[R] C ⧸ J) (hf : ∃ n : ℕ, M ^ n ≤ ker f.toRingHom) :
    ∃ g : B →ₐ[R] C, (∃ n : ℕ, M ^ n ≤ ker g.toRingHom) ∧ (mkₐ R J).comp g = f := by
  refine h.exists_lift_of_range_le (mkₐ R J) ?_ f (fun y _ ↦ mkₐ_surjective R J y) hf
  simpa only [mkₐ_toRingHom, Ideal.mk_ker] using hJ

variable {I J : Ideal C} {f : B →ₐ[R] C ⧸ J}

/-- A continuous approximation modulo `I ^ n` with the same reduction as `f` modulo
`J + I ^ n`. The common representative formulation lets us lift the pair of maps. -/
private def Approx (M : Ideal B) (I : Ideal C) (f : B →ₐ[R] C ⧸ J) (n : ℕ) :=
  {g : B →ₐ[R] C ⧸ I ^ n // (∃ m : ℕ, M ^ m ≤ ker g.toRingHom) ∧
    ∀ x, ∃ y, mk J y = f x ∧ mk (I ^ n) y = g x}

-- In the product the two components remember the approximation modulo I ^ n
-- and the prescribed value modulo J + I ^ (n + 1), respectively.
private theorem exists_next (h : AdicFormallySmooth R M)
    (hJ : ∃ k : ℕ, J ^ k ≤ I)
    (hf : ∃ m : ℕ, (M ^ m).map f.toRingHom ≤ I.map (mk J))
    (n : ℕ) (g : Approx M I f n) :
    ∃ l : Approx M I f (n + 1),
      (factorₐ R (Ideal.pow_le_pow_right n.le_succ)).comp l.val = g.val := by
  let L := I ^ (n + 1)
  let p := factorₐ R (Ideal.pow_le_pow_right (I := I) n.le_succ)
  let q := factorₐ R (le_sup_right : L ≤ J ⊔ L)
  let t := (factorₐ R (le_sup_left : J ≤ J ⊔ L)).comp f
  have hp : IsNilpotent (ker (p.prod q).toRingHom) := by
    obtain ⟨k, hk⟩ := hJ
    have hker : ker (p.prod q).toRingHom ≤ J.map (mk L) := by
      have he : ker (q : C ⧸ L →+* C ⧸ J ⊔ L) = J.map (mk L) := by
        simpa only [DoubleQuot.quotLeftToQuotSup, q, coe_factorₐ, factor_ker, sup_comm L J] using
          DoubleQuot.ker_quotLeftToQuotSup L J
      rw [← he]
      exact fun x hx ↦ mem_ker.mpr (congrArg Prod.snd (mem_ker.mp hx))
    refine ⟨k * (n + 1), eq_bot_mono (Ideal.pow_right_mono hker _) ?_⟩
    rw [← Ideal.map_pow, pow_mul]
    exact Ideal.map_mk_eq_bot_of_le (Ideal.pow_right_mono hk _)
  have hr : (g.val.prod t).range ≤ (p.prod q).range := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, hy'⟩ := g.property.2 x
    have hq : q (mk L y) = t x := by
      simp only [q, t, AlgHom.comp_apply, ← hy, factorₐ_apply_mk]
    exact ⟨mk L y, Prod.ext ((factorₐ_apply_mk R _ y).trans hy') hq⟩
  have ht : ∃ m : ℕ, M ^ m ≤ ker t.toRingHom := by
    obtain ⟨m, hm⟩ := hf
    have hker : ker t.toRingHom = (L.map (mk J)).comap f.toRingHom := by
      simp only [t, AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom, coe_factorₐ, ← comap_ker]
      simp only [← DoubleQuot.ker_quotLeftToQuotSup J L, DoubleQuot.quotLeftToQuotSup]
    refine ⟨m * (n + 1), ?_⟩
    rw [hker, ← Ideal.map_le_iff_le_comap]
    simpa only [L, pow_mul, Ideal.map_pow] using Ideal.pow_right_mono hm (n + 1)
  obtain ⟨a, ha⟩ := g.property.1
  obtain ⟨b, hb⟩ := ht
  obtain ⟨l, hl, he⟩ := h.exists_lift_of_range_le _ hp _ hr
    ⟨a + b, fun x hx ↦ mem_ker.mpr (Prod.ext
      (mem_ker.mp (ha (Ideal.pow_le_pow_right (Nat.le_add_right a b) hx)))
      (mem_ker.mp (hb (Ideal.pow_le_pow_right (Nat.le_add_left b a) hx))))⟩
  refine ⟨⟨l, hl, fun x ↦ ?_⟩, AlgHom.ext fun x ↦ congrArg Prod.fst (DFunLike.congr_fun he x)⟩
  have hx : q (l x) = t x := congrArg Prod.snd (DFunLike.congr_fun he x)
  have hz : (Submodule.quotientInfSupShortComplex J L).g.hom (f x, l x) = 0 := by
    rw [Submodule.quotientInfSupShortComplex_g_hom]
    simpa only [LinearMap.coprod_apply, LinearMap.neg_apply, Submodule.factor_eq_factor,
      q, t, AlgHom.comp_apply, factorₐ_apply, ← sub_eq_add_neg] using sub_eq_zero.mpr hx.symm
  obtain ⟨w, hw⟩ := (CategoryTheory.ShortComplex.moduleCat_exact_iff _).mp
    (Submodule.shortExact_quotientInfSupShortComplex J L).exact (f x, l x) hz
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (J ⊓ L) w
  rw [Submodule.quotientInfSupShortComplex_f_mk] at hw
  exact ⟨y, by simpa only [mk_eq_mk, Prod.mk.injEq] using hw⟩

private theorem exists_approx (h : AdicFormallySmooth R M) (hJ : ∃ k : ℕ, J ^ k ≤ I)
    (hf : ∃ m : ℕ, (M ^ m).map f.toRingHom ≤ I.map (mk J)) :
    ∃ g : ∀ n, Approx M I f n, ∀ {m n} (hmn : m ≤ n),
      (factorₐ R (Ideal.pow_le_pow_right hmn)).comp (g n).val = (g m).val := by
  have : Subsingleton (C ⧸ I ^ 0) := by simp
  let g₀ : Approx M I f 0 := ⟨default, ⟨0, fun _ _ ↦ mem_ker.mpr (Subsingleton.elim ..)⟩,
    fun x ↦ by
      obtain ⟨y, hy⟩ := mk_surjective (f x)
      exact ⟨y, hy, Subsingleton.elim ..⟩⟩
  choose step hstep using h.exists_next hJ hf
  let g : ∀ n, Approx M I f n := Nat.rec g₀ step
  refine ⟨g, fun {m n} hmn ↦ AlgHom.ext fun x ↦ Eq.symm ?_⟩
  exact eq_factor_of_eq_factor_succ (I := (I ^ ·)) (fun _ _ h ↦ Ideal.pow_le_pow_right h)
    (fun i ↦ (g i).val x) (fun i ↦ (DFunLike.congr_fun (hstep i (g i)) x).symm) hmn

/-- Let `C` be `I`-adically complete and separated and `J` a closed ideal with some power
contained in `I`. Every continuous `R`-algebra map from the formally smooth `M`-adic algebra
`B` to `C ⧸ J` with its quotient adic topology lifts continuously to `C`. -/
@[stacks 07EA "Lemma 07NJ for a discrete base"]
theorem lift_adic (h : AdicFormallySmooth R M) [IsAdicComplete I C]
    (hclosed : @IsClosed C I.adicTopology (J : Set C)) (hJ : ∃ k : ℕ, J ^ k ≤ I)
    (f : B →ₐ[R] C ⧸ J)
    (hf : @Continuous _ _ M.adicTopology (I.map (mk J)).adicTopology f) :
    ∃ g : B →ₐ[R] C, @Continuous _ _ M.adicTopology I.adicTopology g ∧ (mkₐ R J).comp g = f := by
  let := M.adicTopology
  let := I.adicTopology
  let := (I.map (mk J)).adicTopology
  obtain ⟨m, -, hm⟩ := (IsAdic.continuous_iff_exists_pos_pow_map_le
    (I := M) (J := I.map (mk J)) (f := f.toRingHom) rfl rfl).mp hf
  obtain ⟨g, hg⟩ := h.exists_approx (f := f) hJ ⟨m, hm⟩
  let l := IsAdicComplete.liftAlgHom I (fun n ↦ (g n).val) hg
  have hl (n : ℕ) (x : B) : mk (I ^ n) (l x) = (g n).val x :=
    IsAdicComplete.mk_liftAlgHom I _ hg n x
  refine ⟨l, ?_, AlgHom.ext fun x ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (g 1).property.1
    refine (IsAdic.continuous_iff_exists_pos_pow_map_le (I := M) (J := I)
      (f := l.toRingHom) rfl rfl).mpr ⟨n + 1, n.succ_pos, Ideal.map_le_iff_le_comap.mpr ?_⟩
    intro x hx
    have hx' : (g 1).val x = 0 := mem_ker.mp (hn (Ideal.pow_le_pow_right n.le_succ hx))
    simpa using (eq_zero_iff_mem.mp ((hl 1 x).trans hx'))
  · obtain ⟨z, hz⟩ := mk_surjective (f x)
    rw [AlgHom.comp_apply, mkₐ_eq_mk, ← hz, Ideal.Quotient.eq]
    suffices l x - z ∈ (J : Set C) from this
    rw [← hclosed.closure_eq, mem_closure_iff_nhds]
    intro U hU
    obtain ⟨n, -, hn⟩ := (I.hasBasis_nhds_adic _).mem_iff.mp hU
    obtain ⟨y, hy, hy'⟩ := (g n).property.2 x
    refine ⟨y - z, hn ⟨y - l x, Ideal.Quotient.eq.mp (hy'.trans (hl n x).symm), ?_⟩,
      Ideal.Quotient.eq.mp (hy.trans hz.symm)⟩
    exact (add_comm _ _).trans (sub_add_sub_cancel ..)

end AdicFormallySmooth

/-- The topological formulation of adic formal smoothness using discrete square-zero tests.
The discrete topologies are specified explicitly, independently of any ambient topologies. -/
theorem adicFormallySmooth_iff : AdicFormallySmooth R M ↔
    ∀ ⦃C : Type max u v⦄ [CommRing C] [Algebra R C] (J : Ideal C), J ^ 2 = ⊥ →
      ∀ f : B →ₐ[R] C ⧸ J, @Continuous _ _ M.adicTopology ⊥ f →
        ∃ g : B →ₐ[R] C, @Continuous _ _ M.adicTopology ⊥ g ∧ (mkₐ R J).comp g = f := by
  have discrete {D : Type max u v} [CommRing D] [Algebra R D] (f : B →ₐ[R] D) :
      @Continuous _ _ M.adicTopology ⊥ f ↔ ∃ n : ℕ, M ^ n ≤ ker f.toRingHom := by
    let := M.adicTopology
    let := (⊥ : TopologicalSpace D)
    have := discreteTopology_bot D
    exact IsAdic.continuous_iff_exists_pow_le_ker (I := M) (f := f.toRingHom) rfl
  simp only [discrete, adicFormallySmooth_def]

end TauCeti.Algebra
