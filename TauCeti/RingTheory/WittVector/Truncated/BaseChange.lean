/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import TauCeti.RingTheory.WittVector.Truncated.Basic
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.Perfect.TensorProduct
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.RingHom.FaithfullyFlat
import TauCeti.RingTheory.WittVector.BaseChange
import TauCeti.RingTheory.WittVector.Defs
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.Teichmuller.Coeff

/-!
# Flatness and base change of truncated Witt vectors of perfect rings

Let `p` be a prime and consider perfect rings in which `p = 0`, the zero ring included. This file
shows that `R ↦ W_n(R)` preserves flat maps, faithfully flat maps and tensor products of such
rings.

All results come from the corresponding statements modulo `p` in
`TauCeti.RingTheory.WittVector.BaseChange`, since `p` is regular on `W(A)` and
`W_n(A) = W(A) ⧸ (p ^ n)` for perfect `A`. The spectra of `W_n(R)` and `R` agree for `n ≠ 0`, which
gives surjectivity on spectra.

## Main results

* `TruncatedWittVector.isHomeomorph_comap_constantCoeff`: the zeroth coordinate `W_n(R) → R`
  induces a homeomorphism of spectra, for every ring `R` with `p = 0` and `n ≠ 0`.
* `TruncatedWittVector.flat_map`, `TruncatedWittVector.faithfullyFlat_map`: if `R → A` is flat,
  respectively faithfully flat, then so is `W_n(R) → W_n(A)`.
* `TruncatedWittVector.faithfullyFlat_pi_map`: if `R → ∏ Bᵢ` is faithfully flat for a
  family `R → Bᵢ`, then so is `W_n(R) → ∏ W_n(Bᵢ)`.
* `TruncatedWittVector.faithfullyFlat_pi_map`: if `R → ∏ Bᵢ` is faithfully flat for a finite
  family, then so is `W_n(R) → ∏ W_n(Bᵢ)`.
* `TruncatedWittVector.bijective_productMap`: `W_n(A) ⊗[W_n(R)] W_n(B) → W_n(A ⊗[R] B)` is
  bijective.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §4, where truncated Witt vectors of perfect rings are used to descend vector bundles.
-/

public section

open TensorProduct Pointwise

namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime] {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]

/-- For a ring `R` with `p = 0` and `n ≠ 0`, the zeroth coordinate `W_n(R) → R` induces a
homeomorphism of spectra: it is surjective, and its kernel consists of nilpotent elements since
`V(y) ^ (n + 1) = p ^ n * V(y ^ (n + 1))`. The ring `R` need not be perfect. -/
theorem isHomeomorph_comap_constantCoeff {n : ℕ} [NeZero n] (hR : (p : R) = 0) :
    IsHomeomorph (PrimeSpectrum.comap (constantCoeff : TruncatedWittVector p n R →+* R)) := by
  refine PrimeSpectrum.isHomeomorph_comap _ (fun x ↦ ⟨1, one_pos, ?_⟩) fun x hx ↦ ?_
  · simpa using constantCoeff_surjective (p := p) (n := n) x
  · obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n R x
    rw [RingHom.mem_ker, constantCoeff_wittVector_truncate] at hx
    obtain ⟨y, rfl⟩ : ∃ y, x = WittVector.verschiebung y :=
      ⟨_, WittVector.eq_iterate_verschiebung (n := 1) fun i hi ↦ by rwa [Nat.lt_one_iff.1 hi]⟩
    refine mem_nilradical.2 ⟨n + 1, ?_⟩
    rw [← map_pow, WittVector.verschiebung_pow_succ, map_mul, map_pow, map_natCast,
      natCast_pow_eq_zero hR, zero_mul]

/-- For a perfect ring `A` with `p = 0`, possibly zero, `p` is regular on `W(A)`, over any ring
acting on it. -/
private theorem isSMulRegular_wittVector [PerfectRing A p] (hA : (p : A) = 0) (S : Type*)
    [CommRing S] [Algebra S (WittVector p A)] : IsSMulRegular (WittVector p A) (p : S) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Function.injective_of_subsingleton _
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hA
  rw [← isSMulRegular_algebraMap_iff (WittVector p A), map_natCast]
  exact WittVector.isRegular_natCast.left.isSMulRegular

/-- **Truncated Witt vectors preserve flatness.** If `f : R → A` is a flat map of perfect rings
with `p = 0`, then `W_n(R) → W_n(A)` is flat. -/
theorem flat_map (hR : (p : R) = 0) [PerfectRing R p] [PerfectRing A p] {f : R →+* A}
    (hf : f.Flat) (n : ℕ) : (map (p := p) n f).Flat := by
  rcases subsingleton_or_nontrivial A with _ | _
  · algebraize [map (p := p) n f]
    exact Module.Flat.of_free
  have := f.domain_nontrivial
  have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hR
  have : CharP A p := TauCeti.charP_of_ringHom_of_prime f p
  algebraize [f, WittVector.map (p := p) f, map (p := p) n f]
  let W := WittVector p R
  let I := Ideal.span {(p : W) ^ n}
  have : Module.Flat (W ⧸ Ideal.span {(p : W)})
      (WittVector p A ⧸ Ideal.span {(p : W)} • (⊤ : Submodule W (WittVector p A))) :=
    WittVector.flat_quotient_span_natCast p (fun _ ↦ rfl) (surjective_frobenius A p)
      (surjective_frobenius R p)
  have hflat := Module.Flat.quotient_span_singleton_pow_smul_top (R := W)
    (isSMulRegular_wittVector (map_natCast f p ▸ hR ▸ map_zero f) W) n
  let e : W ⧸ I ≃+* TruncatedWittVector p n R := WittVector.quotientPPowEquiv n
  let := e.symm.toRingHom.toAlgebra
  let := (map (p := p) n f |>.comp e.toRingHom).toAlgebra
  let := (map (p := p) n f |>.comp (WittVector.truncate n)).toAlgebra
  have : IsScalarTower W (W ⧸ I) (TruncatedWittVector p n A) := .of_algebraMap_eq fun x ↦
    congrArg (map n f) (WittVector.quotientPPowEquiv_mk n x).symm
  have : IsScalarTower (TruncatedWittVector p n R) (W ⧸ I) (TruncatedWittVector p n A) :=
    .of_algebraMap_eq fun x ↦ by simp [RingHom.algebraMap_toAlgebra]
  let l : WittVector p A →ₗ[W] TruncatedWittVector p n A :=
    { WittVector.truncate (p := p) (R := A) n with
      map_smul' := fun r x ↦ by
        rw [Algebra.smul_def, Algebra.smul_def]
        exact (map_mul _ _ _).trans
          (congrArg (· * WittVector.truncate n x) (map_wittVector_truncate n f r).symm) }
  have hl : LinearMap.ker l = I • ⊤ := by
    ext x
    rw [Submodule.ideal_span_singleton_smul]
    exact WittVector.truncate_eq_zero_iff_mem_pow_smul_top (CharP.cast_eq_zero A p) W
  have hl' : Function.Surjective l := WittVector.truncate_surjective p n A
  have : Module.Flat (W ⧸ I) (TruncatedWittVector p n A) :=
    .of_linearEquiv (((Submodule.quotEquivOfEq _ _ hl.symm).trans
      (l.quotKerEquivOfSurjective hl')).extendScalarsOfSurjective Ideal.Quotient.mk_surjective).symm
  have : Module.Flat (TruncatedWittVector p n R) (W ⧸ I) :=
    RingHom.Flat.of_bijective e.symm.bijective
  exact Module.Flat.trans (TruncatedWittVector p n R) (W ⧸ I) (TruncatedWittVector p n A)

/-- **Truncated Witt vectors preserve faithful flatness.** If `f : R → A` is a faithfully flat map
of perfect rings with `p = 0`, then `W_n(R) → W_n(A)` is faithfully flat. -/
theorem faithfullyFlat_map (hR : (p : R) = 0) [PerfectRing R p] [PerfectRing A p] {f : R →+* A}
    (hf : f.FaithfullyFlat) (n : ℕ) : (map (p := p) n f).FaithfullyFlat := by
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective] at hf ⊢
  refine ⟨flat_map hR hf.1 n, fun P ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · -- In length `0` we have `1 = p ^ 0 = 0`, so there are no primes.
    exact (P.isPrime.one_notMem (pow_zero (p : TruncatedWittVector p 0 R) ▸
      natCast_pow_eq_zero hR 0 ▸ P.asIdeal.zero_mem)).elim
  have : NeZero n := ⟨hn⟩
  obtain ⟨P, rfl⟩ := (isHomeomorph_comap_constantCoeff (p := p) (n := n) hR).surjective P
  obtain ⟨Q, rfl⟩ := hf.2 P
  refine ⟨Q.comap constantCoeff, ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply]
  exact congrArg (PrimeSpectrum.comap · Q) (RingHom.ext fun x ↦ constantCoeff_map f x)

/-- **Truncated Witt vectors preserve fpqc covering families.** Let `fᵢ : R → Bᵢ` be maps of perfect
rings with `p = 0`. If `R → ∏ Bᵢ` is faithfully flat, then so is `W_n(R) → ∏ W_n(Bᵢ)`. -/
theorem faithfullyFlat_pi_map {ι : Type*} {B : ι → Type*} [∀ i, CommRing (B i)]
    (hR : (p : R) = 0) [PerfectRing R p] [∀ i, PerfectRing (B i) p] {f : ∀ i, R →+* B i}
    (hf : (RingHom.pi f).FaithfullyFlat) (n : ℕ) :
    (RingHom.pi fun i ↦ map (p := p) n (f i)).FaithfullyFlat := by
  have : PerfectRing (∀ i, B i) p := ⟨.piMap fun i ↦ PerfectRing.bijective_frobenius⟩
  have h : (RingHom.pi fun i ↦ map (p := p) n (f i)) =
      (RingHom.pi fun i ↦ map n (Pi.evalRingHom B i)).comp (map n (RingHom.pi f)) :=
    RingHom.ext fun x ↦ funext fun i ↦
      RingHom.congr_fun (map_comp n (RingHom.pi f) (Pi.evalRingHom B i)) x
  exact h ▸ (faithfullyFlat_map hR hf n).comp (.of_bijective (bijective_pi_map_evalRingHom n B))

/-- Let `C` be perfect with `p = 0` and let `θ : T → W(C)` be a map of `S`-algebras which is
bijective modulo `p ^ n`. If `T'` is a quotient of `T` in which `p ^ n = 0`, then a map
`g : T' → W_n(C)` compatible with `θ` is bijective. -/
private theorem bijective_of_bijective_quotSMulTop_map {S T T' C : Type*} [CommRing S] [CommRing T]
    [Algebra S T] [CommRing T'] [CommRing C] [PerfectRing C p] (hC : (p : C) = 0)
    [Algebra S (WittVector p C)] {n : ℕ} {θ : T →ₐ[S] WittVector p C}
    (hθ : Function.Bijective (QuotSMulTop.map ((p : S) ^ n) θ.toLinearMap)) {π : T →+* T'}
    (hπ : Function.Surjective π) (hT' : (p : T') ^ n = 0) {g : T' →+* TruncatedWittVector p n C}
    (hg : ∀ t, g (π t) = WittVector.truncate n (θ t)) : Function.Bijective g := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := hπ u
    rw [hg, WittVector.truncate_eq_zero_iff_mem_pow_smul_top hC S] at hu
    obtain ⟨t, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 <|
      QuotSMulTop.map_injective_iff_comap_smul_top_le.1 hθ.1 hu
    rw [Algebra.smul_def, map_pow, map_natCast, map_mul, map_pow, map_natCast, hT', zero_mul]
  · obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p n _ y
    obtain ⟨_, ⟨t, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 <|
      (QuotSMulTop.map_surjective_iff_range_sup_smul_top_eq_top.1 hθ.2).ge
        (Submodule.mem_top (x := y))
    exact ⟨π t, by rw [hg, map_add, (WittVector.truncate_eq_zero_iff_mem_pow_smul_top hC S).2 hz,
      add_zero, AlgHom.toLinearMap_apply]⟩

section Tensor

variable {n : ℕ} [Algebra R A] [Algebra R B]
  [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n A)]
  [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n B)]
  [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n (A ⊗[R] B))]
  [PerfectRing R p] [PerfectRing A p] [PerfectRing B p] (hR : (p : R) = 0)
  (hA : algebraMap (TruncatedWittVector p n R) (TruncatedWittVector p n A) = map n (algebraMap R A))
  (hB : algebraMap (TruncatedWittVector p n R) (TruncatedWittVector p n B) = map n (algebraMap R B))
  {i₁ : TruncatedWittVector p n A →ₐ[TruncatedWittVector p n R] TruncatedWittVector p n (A ⊗[R] B)}
  {i₂ : TruncatedWittVector p n B →ₐ[TruncatedWittVector p n R] TruncatedWittVector p n (A ⊗[R] B)}
  (h₁ : ∀ x, i₁ x = map n (algebraMap A (A ⊗[R] B)) x)
  (h₂ : ∀ x, i₂ x = map n (Algebra.TensorProduct.includeRight (R := R) (A := A)).toRingHom x)

omit [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n (A ⊗[R] B))] [PerfectRing R p]
  [PerfectRing A p] [PerfectRing B p] in
include hA hB in
/-- The truncations of `W(A)` and `W(B)` induce a surjective ring homomorphism
`W(A) ⊗[W(R)] W(B) → W_n(A) ⊗[W_n(R)] W_n(B)`. -/
private theorem exists_surjective_tensorProduct_truncate
    [Algebra (WittVector p R) (WittVector p A)] [Algebra (WittVector p R) (WittVector p B)]
    (hA' : ∀ x, algebraMap (WittVector p R) (WittVector p A) x =
      WittVector.map (algebraMap R A) x)
    (hB' : ∀ x, algebraMap (WittVector p R) (WittVector p B) x =
      WittVector.map (algebraMap R B) x) :
    ∃ π : WittVector p A ⊗[WittVector p R] WittVector p B →+*
        TruncatedWittVector p n A ⊗[TruncatedWittVector p n R] TruncatedWittVector p n B,
      Function.Surjective π ∧
        ∀ a b, π (a ⊗ₜ b) = WittVector.truncate n a ⊗ₜ WittVector.truncate n b := by
  let := ((algebraMap (TruncatedWittVector p n R) (TruncatedWittVector p n A
    ⊗[TruncatedWittVector p n R] TruncatedWittVector p n B)).comp (WittVector.truncate n)).toAlgebra
  let k₁ : WittVector p A →ₐ[WittVector p R]
      TruncatedWittVector p n A ⊗[TruncatedWittVector p n R] TruncatedWittVector p n B :=
    { Algebra.TensorProduct.includeLeftRingHom.comp (WittVector.truncate n) with
      commutes' r := (congrArg (Algebra.TensorProduct.includeLeftRingHom <| WittVector.truncate n ·)
        (hA' r)).trans <| congrArg Algebra.TensorProduct.includeLeftRingHom <|
          (map_wittVector_truncate n _ r).symm.trans (DFunLike.congr_fun hA _).symm }
  let k₂ : WittVector p B →ₐ[WittVector p R]
      TruncatedWittVector p n A ⊗[TruncatedWittVector p n R] TruncatedWittVector p n B :=
    { (Algebra.TensorProduct.includeRight (R := TruncatedWittVector p n R)
        (A := TruncatedWittVector p n A)).toRingHom.comp (WittVector.truncate n) with
      commutes' r := (congrArg (Algebra.TensorProduct.includeRight <| WittVector.truncate n ·)
        (hB' r)).trans <| (congrArg Algebra.TensorProduct.includeRight <|
          (map_wittVector_truncate n _ r).symm.trans (DFunLike.congr_fun hB _).symm).trans
            (Algebra.TensorProduct.includeRight.commutes _) }
  have hπ (a : WittVector p A) (b : WittVector p B) : Algebra.TensorProduct.productMap k₁ k₂
      (a ⊗ₜ b) = WittVector.truncate n a ⊗ₜ WittVector.truncate n b :=
    (Algebra.TensorProduct.productMap_apply_tmul k₁ k₂ a b).trans <|
      (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one, one_mul])
  refine ⟨(Algebra.TensorProduct.productMap k₁ k₂).toRingHom, fun u ↦ ?_, hπ⟩
  induction u with
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ _ _⟩
  | tmul a b =>
    obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p n A a
    obtain ⟨b, rfl⟩ := WittVector.truncate_surjective p n B b
    exact ⟨a ⊗ₜ b, hπ a b⟩

include hR hA hB h₁ h₂ in
/-- **Truncated Witt vectors commute with tensor products of perfect rings.** Let `A` and `B` be
algebras over `R`, all three rings being perfect with `p = 0`. Then the ring map
`W_n(A) ⊗[W_n(R)] W_n(B) → W_n(A ⊗[R] B)`, given on the factors by functoriality, is bijective. -/
theorem bijective_productMap :
    Function.Bijective (Algebra.TensorProduct.productMap i₁ i₂) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
  rcases subsingleton_or_nontrivial B with _ | _
  · exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
  have := (algebraMap R A).domain_nontrivial
  have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hR
  have : CharP A p := TauCeti.charP_of_ringHom_of_prime (algebraMap R A) p
  have : CharP B p := TauCeti.charP_of_ringHom_of_prime (algebraMap R B) p
  have hp : (p : A ⊗[R] B) = 0 := by rw [← map_natCast (algebraMap R (A ⊗[R] B)), hR, map_zero]
  have : PerfectRing (A ⊗[R] B) p := by
    rcases subsingleton_or_nontrivial (A ⊗[R] B) with _ | _
    · exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
    · exact Algebra.TensorProduct.perfectRing p
  let W := WittVector p R
  let := (WittVector.map (p := p) (algebraMap R A)).toAlgebra
  let := (WittVector.map (p := p) (algebraMap R B)).toAlgebra
  let := (WittVector.map (p := p) (algebraMap R (A ⊗[R] B))).toAlgebra
  let j₁ : WittVector p A →ₐ[W] WittVector p (A ⊗[R] B) :=
    { WittVector.map (algebraMap A (A ⊗[R] B)) with
      commutes' r := (RingHom.congr_fun (WittVector.map_comp _ _) r).symm }
  let j₂ : WittVector p B →ₐ[W] WittVector p (A ⊗[R] B) :=
    { WittVector.map (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom with
      commutes' r := (RingHom.congr_fun (WittVector.map_comp _ _) r).symm.trans <|
        congrArg (WittVector.map · r) (Algebra.TensorProduct.includeRight.comp_algebraMap) }
  -- `W(A) ⊗ W(B) → W(A ⊗ B)` is bijective modulo `p`, hence modulo `p ^ n`
  have hθ := (isSMulRegular_wittVector hp W).bijective_quotSMulTop_map_pow
    (WittVector.bijective_quotSMulTop_map_productMap p (i₁ := j₁) (i₂ := j₂) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (surjective_frobenius A p) (surjective_frobenius B p) (fun _ ↦ rfl)
      (fun _ ↦ rfl)) n
  obtain ⟨π, hπ, hπ'⟩ := exists_surjective_tensorProduct_truncate (n := n) hA hB
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine bijective_of_bijective_quotSMulTop_map hp hθ hπ ?_
    (g := (Algebra.TensorProduct.productMap i₁ i₂).toRingHom) fun t ↦ ?_
  · rw [← map_natCast (algebraMap (TruncatedWittVector p n R) _), ← map_pow,
      natCast_pow_eq_zero hR, map_zero]
  · -- Forget that `productMap i₁ i₂` was regarded as a ring homomorphism.
    change Algebra.TensorProduct.productMap i₁ i₂ (π t) = _
    induction t with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      rw [hπ', Algebra.TensorProduct.productMap_apply_tmul, h₁, h₂, map_wittVector_truncate,
        map_wittVector_truncate, ← map_mul]
      exact congrArg _ (Algebra.TensorProduct.productMap_apply_tmul j₁ j₂ a b).symm

end Tensor

end TruncatedWittVector
