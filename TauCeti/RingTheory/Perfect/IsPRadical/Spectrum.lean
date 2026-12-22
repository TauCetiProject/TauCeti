/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsPerfectClosure
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Oka
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.LocalRing.ResidueField.PurelyInseparable

/-!
# Integral ring maps in characteristic `p` which are bijective on spectra and radicial

Let `φ : A →+* B` be a ring map with `p = 0` in `A`. If `φ` is integral, `Spec B → Spec A` is
bijective and the residue field extensions are purely inseparable, for instance if
`Spec B → Spec A` is a universal homeomorphism, then `φ` is `p`-radical (Mathlib's `IsPRadical`):
every `b : B` has some power `b ^ p ^ n` in the image of `A`, and the kernel of `φ` is nil. This is
the converse, in characteristic `p`, of the fact that a `p`-radical map induces a universal
homeomorphism of spectra (Stacks, Tag 0CNF), whose topological part is
`IsPRadical.isHomeomorph_comap`. There is no finiteness assumption.

The proof fixes `b` and replaces `B` by the finite `A`-algebra `A[b]`. Say that an ideal `I` of `A`
is *good* if some `b ^ p ^ n` lies in `A` modulo `I B`. Then:

* an ideal containing the product of two good ideals is good, because two elements of `A` which
  agree on `V(I₁) ∩ V(I₂)` can be glued after raising them to a `p ^ k`-th power. Hence being good
  is an Oka property, and an ideal maximal among those which are not good is prime;
* a prime `q` such that every strictly larger ideal is good is good. Some `t * b ^ p ^ n` with
  `t ∉ q` lies in `A` modulo `q B`, by the hypothesis on the residue field at `q`; then a power of
  `t` multiplies the `p ^ n`-th powers of `B` into `A` modulo `q B`, and one concludes from the
  goodness of `q` and that power of `t`.

By Zorn's lemma every ideal is good, in particular the zero ideal.

## Main results

* `IsPRadical.of_isIntegral_of_bijective_comap_of_residueField`: the criterion in terms of residue
  fields.
* `IsPRadical.of_bijective_comap_of_injective_comp`: the criterion in terms of homomorphisms to
  fields.

## References

* The Stacks Project, [Tag 0CNF](https://stacks.math.columbia.edu/tag/0CNF), universal
  homeomorphisms in characteristic `p`.
-/

public section

universe u

namespace TauCeti

section Core

variable {A C : Type*} [CommRing A] [CommRing C] [Algebra A C] {p : ℕ}

/-- Modulo the extension of `I`, some `p ^ n`-th power of `b` comes from `A`. -/
private def PowMemModulo (p : ℕ) (b : C) (I : Ideal A) : Prop :=
  ∃ (n : ℕ) (a : A), b ^ p ^ n - algebraMap A C a ∈ I.map (algebraMap A C)

variable [hp : Fact p.Prime] [CharP C p]

private theorem pow_sub_mem {I : Ideal A} {b : C} {a : A} {n : ℕ}
    (h : b ^ p ^ n - algebraMap A C a ∈ I.map (algebraMap A C)) (m : ℕ) :
    b ^ p ^ (n + m) - algebraMap A C (a ^ p ^ m) ∈ I.map (algebraMap A C) := by
  have := Ideal.pow_mem_of_mem _ h (p ^ m) (pow_pos hp.out.pos m)
  rwa [sub_pow_char_pow, ← pow_mul, ← pow_add, ← map_pow] at this

/-- An ideal containing the product of two ideals satisfying `PowMemModulo` satisfies it. -/
private theorem PowMemModulo.of_mul_le [CharP A p]
    (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap A C))) {b : C}
    {I₁ I₂ I : Ideal A} (h₁ : PowMemModulo p b I₁) (h₂ : PowMemModulo p b I₂)
    (hI : I₁ * I₂ ≤ I) : PowMemModulo p b I := by
  obtain ⟨n₁, a₁, h₁⟩ := h₁
  obtain ⟨n₂, a₂, h₂⟩ := h₂
  replace h₁ := pow_sub_mem h₁ n₂
  replace h₂ := pow_sub_mem h₂ n₁
  rw [add_comm n₂] at h₂
  generalize a₁ ^ p ^ n₂ = a₁, a₂ ^ p ^ n₁ = a₂, n₁ + n₂ = n at h₁ h₂
  -- `a₁ - a₂` lies in the extension of `I₁ ⊔ I₂`, hence in its radical
  have hmem : a₁ - a₂ ∈ (I₁ ⊔ I₂).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro q ⟨hq, hqp⟩
    obtain ⟨Q, hQ⟩ := hsurj ⟨q, hqp⟩
    obtain rfl : Q.asIdeal.comap (algebraMap A C) = q := congrArg PrimeSpectrum.asIdeal hQ
    have h := Q.asIdeal.sub_mem (Ideal.map_le_iff_le_comap.mpr (le_sup_right.trans hq) h₂)
      (Ideal.map_le_iff_le_comap.mpr (le_sup_left.trans hq) h₁)
    simpa using h
  obtain ⟨k, hk⟩ := hmem
  replace hk := Ideal.pow_mem_of_pow_mem _ hk (Nat.lt_pow_self hp.out.one_lt (n := k)).le
  rw [sub_pow_char_pow] at hk
  obtain ⟨i₁, hi₁, i₂, hi₂, hi⟩ := Submodule.mem_sup.mp hk
  replace h₁ := (Ideal.map (algebraMap A C) I₁).add_mem (pow_sub_mem h₁ k)
    (Ideal.mem_map_of_mem _ hi₁)
  replace h₂ := (Ideal.map (algebraMap A C) I₂).sub_mem (pow_sub_mem h₂ k)
    (Ideal.mem_map_of_mem _ hi₂)
  have he : a₂ ^ p ^ k + i₂ = a₁ ^ p ^ k - i₁ := by linear_combination hi
  rw [sub_sub, ← map_add, he] at h₂
  rw [sub_add, ← map_sub] at h₁
  refine ⟨n + k + 1, (a₁ ^ p ^ k - i₁) ^ p ^ 1, ?_⟩
  have h : (b ^ p ^ (n + k) - algebraMap A C (a₁ ^ p ^ k - i₁)) ^ 2 ∈
      (I₁ * I₂).map (algebraMap A C) := by
    rw [sq, Ideal.map_mul]
    exact Ideal.mul_mem_mul h₁ h₂
  replace h := Ideal.pow_mem_of_pow_mem _ h (n := p ^ 1) (by simpa using hp.out.two_le)
  rw [sub_pow_char_pow, ← pow_mul, ← pow_add, ← map_pow] at h
  exact Ideal.map_mono hI h

omit hp [CharP C p] in
/-- A directed union of ideals satisfies `PowMemModulo` only if one of the ideals does. -/
private theorem PowMemModulo.exists_of_sSup {b : C} {S : Set (Ideal A)}
    (hS : IsChain (· ≤ ·) S) (hne : S.Nonempty) (h : PowMemModulo p b (sSup S)) :
    ∃ I ∈ S, PowMemModulo p b I := by
  obtain ⟨n, a, h⟩ := h
  have : Nonempty S := hne.to_subtype
  rw [sSup_eq_iSup', Ideal.map_iSup, Submodule.mem_iSup_of_directed] at h
  · obtain ⟨I, hI⟩ := h
    exact ⟨I, I.property, n, a, hI⟩
  · intro I J
    obtain h | h := hS.total I.property J.property
    · exact ⟨J, Ideal.map_mono h, le_rfl⟩
    · exact ⟨I, le_rfl, Ideal.map_mono h⟩

/-- If some `t * b ^ p ^ n` comes from `A` modulo `I`, then, `b` being a generator of the finite
algebra `C`, one power of `t` multiplies all `p ^ n`-th powers of `C` into `A` modulo `I`. -/
private theorem exists_forall_pow_mul_mem [Module.Finite A C] {b : C}
    (hb : Algebra.adjoin A {b} = ⊤) {I : Ideal A} {t a : A} {n : ℕ}
    (h : algebraMap A C t * b ^ p ^ n - algebraMap A C a ∈ I.map (algebraMap A C)) :
    ∃ N : ℕ, ∀ c : C, ∃ a' : A,
      algebraMap A C (t ^ N) * c ^ p ^ n - algebraMap A C a' ∈ I.map (algebraMap A C) := by
  have key (c : C) : ∃ (N : ℕ) (a' : A),
      algebraMap A C (t ^ N) * c ^ p ^ n - algebraMap A C a' ∈ I.map (algebraMap A C) := by
    have hc : c ∈ Algebra.adjoin A {b} := hb ▸ Algebra.mem_top
    induction hc using Algebra.adjoin_induction with
    | mem x hx => exact ⟨1, a, by simpa [Set.mem_singleton_iff.mp hx] using h⟩
    | algebraMap r => exact ⟨0, r ^ p ^ n, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨N, x', hx⟩ := hx
      obtain ⟨M, y', hy⟩ := hy
      refine ⟨N + M, t ^ M * x' + t ^ N * y', ?_⟩
      convert Ideal.add_mem _ (Ideal.mul_mem_left _ (algebraMap A C (t ^ M)) hx)
        (Ideal.mul_mem_left _ (algebraMap A C (t ^ N)) hy) using 1
      simp only [add_pow_char_pow, map_mul, map_add, map_pow, pow_add]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨N, x', hx⟩ := hx
      obtain ⟨M, y', hy⟩ := hy
      refine ⟨N + M, x' * y', ?_⟩
      convert Ideal.add_mem _ (Ideal.mul_mem_left _ (algebraMap A C (t ^ M) * y ^ p ^ n) hx)
        (Ideal.mul_mem_left _ (algebraMap A C x') hy) using 1
      simp only [mul_pow, map_mul, map_pow, pow_add]
      ring
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := C)
  choose N a' hN using key
  refine ⟨∑ c ∈ s, N c, fun c ↦ ?_⟩
  have hc : c ∈ Submodule.span A (s : Set C) := hs ▸ Submodule.mem_top
  induction hc using Submodule.span_induction with
  | mem x hx =>
    refine ⟨t ^ (∑ c ∈ s.erase x, N c) * a' x, ?_⟩
    convert Ideal.mul_mem_left _ (algebraMap A C (t ^ (∑ c ∈ s.erase x, N c))) (hN x) using 1
    rw [← Finset.add_sum_erase s N hx, pow_add]
    simp only [map_mul]
    ring
  | zero => exact ⟨0, by simp [zero_pow (pow_pos hp.out.pos n).ne']⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx⟩ := hx
    obtain ⟨y', hy⟩ := hy
    refine ⟨x' + y', ?_⟩
    convert Ideal.add_mem _ hx hy using 1
    simp only [add_pow_char_pow, map_add]
    ring
  | smul r x _ hx =>
    obtain ⟨x', hx⟩ := hx
    refine ⟨r ^ p ^ n * x', ?_⟩
    convert Ideal.mul_mem_left _ (algebraMap A C (r ^ p ^ n)) hx using 1
    simp only [Algebra.smul_def, mul_pow, map_mul, map_pow]
    ring

/-- The case of a finite algebra with one generator. -/
private theorem exists_pow_mem_range_of_adjoin_eq_top [CharP A p] [Module.Finite A C]
    (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap A C))) {b : C}
    (hb : Algebra.adjoin A {b} = ⊤)
    (hres : ∀ q : Ideal A, q.IsPrime → ∃ (n : ℕ) (t a : A), t ∉ q ∧
      algebraMap A C t * b ^ p ^ n - algebraMap A C a ∈ q.map (algebraMap A C)) :
    ∃ (n : ℕ) (a : A), algebraMap A C a = b ^ p ^ n := by
  suffices h : ∀ I : Ideal A, PowMemModulo p b I by
    obtain ⟨n, a, h⟩ := h ⊥
    exact ⟨n, a, (sub_eq_zero.mp (by simpa using h)).symm⟩
  by_contra! ⟨I, hI⟩
  have hoka : Ideal.IsOka (PowMemModulo (A := A) p b) := by
    refine ⟨⟨0, 0, by simp [Ideal.map_top]⟩, fun {I a} h₁ h₂ ↦ h₁.of_mul_le hsurj h₂ ?_⟩
    rw [Ideal.sup_mul]
    refine sup_le Ideal.mul_le_left (Ideal.span_singleton_mul_le_iff.mpr fun z hz ↦ ?_)
    simpa [mul_comm] using Ideal.mem_colon_span_singleton.mp hz
  obtain ⟨q, -, hq⟩ : ∃ q, I ≤ q ∧ Maximal (¬PowMemModulo p b ·) q := by
    refine zorn_le_nonempty₀ {I | ¬PowMemModulo p b I} (fun S hS₁ hS₂ J hJ ↦
      ⟨sSup S, fun H ↦ ?_, fun _ ↦ le_sSup⟩) I hI
    obtain ⟨J, hJ, hJ'⟩ := H.exists_of_sSup hS₂ ⟨J, hJ⟩
    exact hS₁ hJ hJ'
  have hqp : q.IsPrime := hoka.isPrime_of_maximal_not hq
  obtain ⟨n, t, a, ht, hta⟩ := hres q hqp
  obtain ⟨N, hN⟩ := exists_forall_pow_mul_mem hb hta
  -- by maximality, `b` is a `p`-power root of `A` modulo `q` and `t ^ N`
  obtain ⟨m, a₁, h₁⟩ : PowMemModulo p b (q ⊔ Ideal.span {t ^ N}) :=
    of_not_not <| hq.not_prop_of_gt <| Submodule.lt_sup_iff_notMem.2 fun h ↦
      ht (hqp.mem_of_pow_mem N h)
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton] at h₁
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp h₁
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy
  obtain ⟨a₂, ha₂⟩ := hN c
  refine hq.prop ⟨m + n, a₁ ^ p ^ n + (t ^ N) ^ (p ^ n - 1) * a₂, ?_⟩
  have hpow : b ^ p ^ (m + n) = algebraMap A C (a₁ ^ p ^ n) + x ^ p ^ n +
      algebraMap A C ((t ^ N) ^ (p ^ n - 1)) * (algebraMap A C (t ^ N) * c ^ p ^ n) := by
    -- `b ^ p ^ m = a₁ + x + t ^ N * c`, and raising to the power `p ^ n` is additive on `C`
    have hb : b ^ p ^ m = algebraMap A C a₁ + x + algebraMap A C (t ^ N) * c := by
      linear_combination -hxy
    have hfrob : (b ^ p ^ m) ^ p ^ n =
        algebraMap A C a₁ ^ p ^ n + x ^ p ^ n + (algebraMap A C (t ^ N) * c) ^ p ^ n := by
      rw [hb, add_pow_char_pow, add_pow_char_pow]
    have hsplit : algebraMap A C (t ^ N) ^ p ^ n =
        algebraMap A C (t ^ N) ^ (p ^ n - 1) * algebraMap A C (t ^ N) :=
      (pow_sub_one_mul (pow_pos hp.out.pos n).ne' _).symm
    rw [pow_add, pow_mul, hfrob, mul_pow, hsplit]
    simp only [map_pow]
    ring
  convert Ideal.add_mem _ (Ideal.pow_mem_of_mem _ hx _ (pow_pos hp.out.pos n))
    (Ideal.mul_mem_left _ (algebraMap A C ((t ^ N) ^ (p ^ n - 1))) ha₂) using 1
  rw [hpow]
  simp only [map_add, map_mul]
  ring

/-- If `t * b ^ p ^ n - a` lies in the only prime of `C` over a prime `q` of `A`, then, after
raising to a power and multiplying by an element outside `q`, it lies in the extension of `q`. -/
private theorem exists_mul_pow_sub_mem_map
    (hinj : Function.Injective (PrimeSpectrum.comap (algebraMap A C))) (Q : PrimeSpectrum C)
    {b : C} {n : ℕ} {t a : A} (ht : algebraMap A C t ∉ Q.asIdeal)
    (hta : algebraMap A C t * b ^ p ^ n - algebraMap A C a ∈ Q.asIdeal) :
    ∃ (n : ℕ) (t a : A), t ∉ Q.asIdeal.comap (algebraMap A C) ∧
      algebraMap A C t * b ^ p ^ n - algebraMap A C a ∈
        (Q.asIdeal.comap (algebraMap A C)).map (algebraMap A C) := by
  set q := Q.asIdeal.comap (algebraMap A C)
  set x := algebraMap A C t * b ^ p ^ n - algebraMap A C a with hx
  -- otherwise a prime containing `q C` and avoiding `x` and `A \ q` would be `Q`
  obtain ⟨s, hs, k, hk⟩ : ∃ s ∉ q, ∃ k : ℕ, algebraMap A C s * x ^ k ∈ q.map (algebraMap A C) := by
    by_contra! H
    have hdisj : Disjoint (q.map (algebraMap A C) : Set C)
        (q.primeCompl.map (algebraMap A C) ⊔ Submonoid.powers x : Submonoid C) := by
      rw [Set.disjoint_left]
      rintro z hz hz'
      obtain ⟨_, ⟨s, hs, rfl⟩, _, ⟨k, rfl⟩, rfl⟩ := Submonoid.mem_sup.mp hz'
      exact H s hs k hz
    obtain ⟨Q', hQ', hle, hd⟩ := Ideal.exists_le_prime_disjoint _ _ hdisj
    rw [Set.disjoint_right] at hd
    have hQQ : (⟨Q', hQ'⟩ : PrimeSpectrum C) = Q := by
      refine hinj (PrimeSpectrum.ext (le_antisymm (fun s hs ↦ ?_)
        (Ideal.map_le_iff_le_comap.mp hle)))
      by_contra hsq
      exact hd (Submonoid.mem_sup_left ⟨s, hsq, rfl⟩) hs
    exact hd (Submonoid.mem_sup_right (Submonoid.mem_powers x))
      (by rwa [SetLike.mem_coe, show Q' = Q.asIdeal from congrArg PrimeSpectrum.asIdeal hQQ])
  have hsx : (algebraMap A C s * x) ^ p ^ k ∈ q.map (algebraMap A C) := by
    refine Ideal.pow_mem_of_pow_mem _ (m := k) ?_ (Nat.lt_pow_self hp.out.one_lt).le
    cases k with
    | zero => exact absurd ((Ideal.map_le_iff_le_comap.mpr (le_refl q) :
        q.map (algebraMap A C) ≤ Q.asIdeal) (by simpa using hk)) hs
    | succ k =>
      rw [mul_pow, pow_succ (algebraMap A C s), mul_assoc]
      exact Ideal.mul_mem_left _ _ hk
  refine ⟨n + k, (s * t) ^ p ^ k, (s * a) ^ p ^ k, fun h ↦ ?_, ?_⟩
  · have hqp : q.IsPrime := Ideal.comap_isPrime _ _
    exact (hqp.mem_or_mem (hqp.mem_of_pow_mem _ h)).elim hs ht
  · convert hsx using 1
    rw [hx, mul_sub, sub_pow_char_pow, pow_add, pow_mul]
    simp only [map_pow, map_mul, mul_pow]
    ring

end Core

/-- **Recognising `p`-radical ring maps.** Let `φ : A →+* B` be an integral ring map of rings in
which `p` vanishes, such that `Spec B → Spec A` is bijective and, for every prime `Q` of `B`, every
element of `B` has some `p ^ n`-th power which becomes a fraction of elements of `A` in the residue
field of `Q`, that is, the residue field extensions are purely inseparable. Then `φ` is
`p`-radical: every element of `B` has some `p ^ n`-th power in the image of `A`, and the kernel of
`φ` is nil. No finiteness is assumed, and `n` depends on the element. -/
theorem _root_.IsPRadical.of_isIntegral_of_bijective_comap_of_residueField {A B : Type*}
    [CommRing A] [CommRing B] (φ : A →+* B) (p : ℕ) [hp : Fact p.Prime] (hA : (p : A) = 0)
    (hint : φ.IsIntegral) (hbij : Function.Bijective (PrimeSpectrum.comap φ))
    (hres : ∀ (Q : PrimeSpectrum B) (b : B), ∃ (n : ℕ) (t a : A),
      φ t ∉ Q.asIdeal ∧ φ t * b ^ p ^ n - φ a ∈ Q.asIdeal) :
    IsPRadical φ p := by
  have hker : RingHom.ker φ ≤ nilradical A := by
    intro x hx
    rw [mem_nilradical, nilpotent_iff_mem_prime]
    intro q hq
    obtain ⟨Q, hQ⟩ := hbij.2 ⟨q, hq⟩
    obtain rfl : Q.asIdeal.comap φ = q := congrArg PrimeSpectrum.asIdeal hQ
    simp [RingHom.mem_ker.mp hx]
  refine ⟨fun b ↦ ?_, hker.trans (pNilradical_eq_nilradical hp.out.one_lt).ge⟩
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact ⟨0, 0, Subsingleton.elim _ _⟩
  algebraize [φ]
  let C := Algebra.adjoin A {b}
  have hBp : CharP B p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by simpa using congrArg φ hA)
  have : Nontrivial A := φ.domain_nontrivial
  have hAp : CharP A p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hA
  have hCp : CharP C p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
    (Subtype.val_injective (by simp))
  have hCB : Function.Surjective (PrimeSpectrum.comap (algebraMap C B)) :=
    (algebraMap_isIntegral_iff.mpr (Algebra.IsIntegral.tower_top A)).comap_surjective
      Subtype.val_injective
  have hcomp : PrimeSpectrum.comap (algebraMap A B) =
      PrimeSpectrum.comap (algebraMap A C) ∘ PrimeSpectrum.comap (algebraMap C B) := by
    rw [← PrimeSpectrum.comap_comp, ← IsScalarTower.algebraMap_eq]
  have hAC : Function.Bijective (PrimeSpectrum.comap (algebraMap A C)) := by
    have hbij' : Function.Bijective (PrimeSpectrum.comap (algebraMap A B)) := hbij
    rw [hcomp] at hbij'
    exact ⟨fun x y h ↦ by
      obtain ⟨x, rfl⟩ := hCB x
      obtain ⟨y, rfl⟩ := hCB y
      rw [hbij'.1 h], hbij'.2.of_comp⟩
  have : Module.Finite A C := Module.Finite.iff_fg.mpr (IsIntegral.fg_adjoin_singleton (hint b))
  let c : C := ⟨b, Algebra.self_mem_adjoin_singleton A b⟩
  have hc : Algebra.adjoin A {c} = ⊤ := by
    rw [← Algebra.adjoin_adjoin_coe_preimage (R := A) (s := {b})]
    congr 1
    ext x
    exact Subtype.ext_iff
  suffices h : ∃ (n : ℕ) (a : A), algebraMap A C a = c ^ p ^ n by
    obtain ⟨n, a, h⟩ := h
    exact ⟨n, a, congrArg Subtype.val h⟩
  refine exists_pow_mem_range_of_adjoin_eq_top hAC.2 hc ?_
  intro q hq
  obtain ⟨Q, hQ⟩ := hbij.2 ⟨q, hq⟩
  obtain rfl : Q.asIdeal.comap φ = q := congrArg PrimeSpectrum.asIdeal hQ
  obtain ⟨n, t, a, ht, hta⟩ := hres Q b
  exact exists_mul_pow_sub_mem_map hAC.1 (Q.comap (algebraMap C B)) ht hta

/-- If restriction along `φ : A →+* B` is injective on homomorphisms to every field, then for every
prime `Q` of `B` and every `b : B`, some `b ^ p ^ n` is a fraction of elements of `A` in the residue
field of `Q`, because the residue field extension at `Q` is purely inseparable
(`Ideal.ResidueField.isPurelyInseparable_of_injective_comp`). -/
private theorem exists_mul_pow_sub_mem {A : Type*} {B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (p : ℕ) [hp : Fact p.Prime] (hA : (p : A) = 0)
    (hφ : ∀ (K : Type u) [Field K], Function.Injective fun g : B →+* K ↦ g.comp φ)
    (Q : Ideal B) [Q.IsPrime] (b : B) :
    ∃ (n : ℕ) (t a : A), φ t ∉ Q ∧ φ t * b ^ p ^ n - φ a ∈ Q := by
  let q := Q.comap φ
  let i : q.ResidueField →+* Q.ResidueField := Ideal.ResidueField.map q Q φ rfl
  algebraize [φ, i]
  have hi (a : A) : algebraMap q.ResidueField Q.ResidueField (algebraMap A _ a) =
      algebraMap B _ (φ a) := Ideal.ResidueField.map_algebraMap q Q φ rfl a
  have : IsScalarTower A q.ResidueField Q.ResidueField := .of_algebraMap_eq fun a ↦ by
    rw [hi, IsScalarTower.algebraMap_apply A B Q.ResidueField, RingHom.algebraMap_toAlgebra]
  have hins : IsPurelyInseparable q.ResidueField Q.ResidueField :=
    Ideal.ResidueField.isPurelyInseparable_of_injective_comp q Q hφ
  have hK : CharP q.ResidueField p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
    (by simpa using congrArg (algebraMap A q.ResidueField) hA)
  have hE : ExpChar q.ResidueField p := .prime hp.out
  obtain ⟨n, z, hz⟩ := IsPurelyInseparable.pow_mem q.ResidueField p (algebraMap B Q.ResidueField b)
  obtain ⟨a, t, ht, rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ q) z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
  have ht' : t ∉ q := fun h ↦ nonZeroDivisors.ne_zero ht (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  refine ⟨n, t, a, ht', ?_⟩
  have ht₀ : algebraMap B Q.ResidueField (φ t) ≠ 0 :=
    fun h ↦ ht' (Ideal.algebraMap_residueField_eq_zero.mp h : φ t ∈ Q)
  -- in the residue field of `Q`, `b ^ p ^ n` is the fraction `a / t`
  rw [← Ideal.algebraMap_residueField_eq_zero, map_sub, map_mul, map_pow, ← hz]
  simp [Ideal.algebraMap_quotient_residueField_mk, hi, mul_div_cancel₀ _ ht₀]

/-- **Universal homeomorphisms in characteristic `p` are `p`-radical.** Let `φ : A →+* B` be a ring
map with `p = 0` in `A`. If `φ` is integral, `Spec B → Spec A` is bijective and restriction along
`φ` is injective on homomorphisms to every field, then `φ` is `p`-radical. These hypotheses hold
when `Spec B → Spec A` is a universal homeomorphism, see
`TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism.isPRadical`. -/
theorem _root_.IsPRadical.of_bijective_comap_of_injective_comp {A : Type*} {B : Type u} [CommRing A]
    [CommRing B] (φ : A →+* B) (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0)
    (hint : φ.IsIntegral) (hbij : Function.Bijective (PrimeSpectrum.comap φ))
    (hφ : ∀ (K : Type u) [Field K], Function.Injective fun g : B →+* K ↦ g.comp φ) :
    IsPRadical φ p :=
  .of_isIntegral_of_bijective_comap_of_residueField φ p hA hint hbij fun Q b ↦
    exists_mul_pow_sub_mem φ p hA hφ Q.asIdeal b

end TauCeti
