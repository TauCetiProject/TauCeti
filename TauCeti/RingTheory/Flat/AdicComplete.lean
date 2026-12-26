/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.Ideal.ArtinRees
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.QuotSMulTop

/-!
# Flatness of adically complete modules

Two criteria reduce flatness of an adically complete module over a noetherian ring `R` to
flatness of its reductions. Neither asks the module to be finite.

Let `I` be an ideal of `R` and `M` an `I`-adically complete `R`-module. If `M ⧸ I ^ n M` is flat
over `R ⧸ I ^ n` for every `n`, then `M` is flat over `R`
(`Module.Flat.of_forall_flat_quotient_pow_of_isAdicComplete`), and conversely
(`Module.flat_iff_forall_flat_quotient_pow_of_isAdicComplete`). Completeness replaces the
finiteness over a noetherian `R`-algebra required by the infinitesimal local criterion
`Module.Flat.of_forall_flat_quotient_pow`. For instance, the `I`-adic completion of a free module
has free reductions, so it is flat; these are the orthonormalizable modules underlying Emerton's
orthonormalizable admissible representations over a complete local noetherian ring
(`TauCeti.IsOrthonormalizable.flat`).

Let `x ∈ R` and let `M` be `x`-adically complete with `x` a nonzerodivisor on `M`. If `M ⧸ x M` is
flat over `R ⧸ (x)`, then `M` is flat over `R`
(`Module.Flat.of_flat_quotSMulTop_of_isAdicComplete`), and conversely
(`Module.flat_quotSMulTop_iff_flat_of_isAdicComplete`).

Nothing is assumed of `M` beyond completeness and `x`-torsion-freeness: it need not be finite
over `R`, nor a module over any noetherian ring. This is the difference from the local criterion
`Module.Flat.of_flat_quotSMulTop`, which asks `M` to be a finite module over a noetherian
`R`-algebra in whose Jacobson radical `x` lies. For `x = p` the criterion reduces flatness of maps
such as `ℤ_p⟦T⟧ → A_inf` of integral `p`-adic Hodge theory to flatness modulo `p`; there
`A_inf = W(O_C♭)` is `p`-adically complete and `p`-torsion-free but far from noetherian. Nor is
`R` assumed complete or `x`-torsion-free.

Completeness cannot be dropped from either criterion: for primes `p ≠ q`, the `ℤ`-module `ℤ ⧸ q`
is `p`-torsion-free and its reductions `(ℤ ⧸ q) ⧸ pⁿ = 0` are flat over `ℤ ⧸ pⁿ`, but `ℤ ⧸ q` is not
flat over `ℤ`; it is not `p`-adically separated. Regularity cannot be dropped from the second
criterion either: `ℤ ⧸ p` is `p`-adically complete and `(ℤ ⧸ p) ⧸ p` is flat over the field
`ℤ ⧸ p`, but `ℤ ⧸ p` is not flat over `ℤ`.

## Implementation notes

The proof is elementary, through the equational criterion for flatness
(`Module.Flat.of_forall_isTrivialRelation`): a relation `∑ i, f i • v i = 0` in `M` must be shown
to come from relations `∑ i, f i * a i = 0` in `R`. Call `v : ι → M` *`d`-related to `f`* if it is
a sum of vectors `fun i ↦ a i • m` with `d ∣ ∑ i, f i * a i`.

* Flatness of `M ⧸ x M` writes any `v` with `∑ i, f i • v i ∈ x M` as an `x`-related vector plus
  `x` times another vector (`Module.Flat.exists_eq_sum_smul_add_smul_of_sum_smul_mem`). This is
  the case `J = (x)` of the relative equational criterion
  `Module.Flat.exists_sub_sum_smul_mem_of_sum_smul_mem`: if `M ⧸ J M` is flat over `R ⧸ J`, a
  solution modulo `J M` of a finite system of linear forms is, modulo `J M`, a combination of
  solutions of the system modulo `J`.
* By induction on `N`, using that `x` is a nonzerodivisor on `M`, any `v` with
  `∑ i, f i • v i ∈ x ^ N M` is an `x ^ N`-related vector plus `x ^ N` times another vector. The
  induction step applies the first point to a relation enlarged by the coefficients produced at
  the previous step.
* The Artin–Rees lemma for the ideals `(x)` and `(f i)` of `R` turns `x ^ (c + 1)`-related
  vectors into `0`-related vectors up to multiples of `x`, for a suitable `c`. So a solution `v`
  of `∑ i, f i • v i = 0` is a `0`-related vector plus `x` times another solution.
* The `0`-related vectors are combinations of finitely many generators of the module of relations
  `{a | ∑ i, f i * a i = 0}`, which is finitely generated because `R` is noetherian. Iterating
  the previous point writes `v` as such a combination with coefficients given by `x`-adically
  convergent series in `M`, and completeness of `M` sums them.

For the criterion modulo the powers of an ideal `I` the argument is shorter, again through the
equational criterion. Fix a finite system of linear forms `f` on `R ^ ι`, and generators `g` of its
module of relations.

* Flatness of `M ⧸ I ^ (n + c) M` writes a solution of the system modulo `I ^ (n + c) M` as a
  combination of solutions of the system modulo `I ^ (n + c)` (the relative equational criterion
  for `J = I ^ (n + c)`), and the Artin–Rees lemma for the
  image of `f` moves these to exact solutions up to depth `n`. So every such solution is an
  `M`-combination of the `g` modulo `I ^ n M`, with a shift `c` depending only on `f`.
* Applied to the system `g`, this shows that the `M`-combinations of the `g` form an `I`-adically
  closed subset of `ι → M`: approximations by them can be corrected to a Cauchy sequence of
  coefficients. Completeness then makes every solution of `f` an exact combination of the `g`.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128
  (2018), Remark 4.31 (stated there for `x = p`, with `R` and `M` rings, and proved with
  pseudo-coherent complexes).
-/

public section

open Pointwise

namespace Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

namespace Flat

/-- The vectors `v : ι → M` which are sums of vectors `fun i ↦ a i • m` with
`d ∣ ∑ i, f i * a i`. -/
private def relSpan (d : R) {ι : Type*} [Fintype ι] (f : ι → R) : Submodule R (ι → M) :=
  Submodule.span R {v | ∃ a : ι → R, d ∣ ∑ i, f i * a i ∧ ∃ m : M, v = fun i ↦ a i • m}

private theorem smul_mem_relSpan {d : R} {ι : Type*} [Fintype ι] {f : ι → R} {a : ι → R}
    (ha : d ∣ ∑ i, f i * a i) (m : M) : (fun i ↦ a i • m) ∈ relSpan d f :=
  Submodule.subset_span ⟨a, ha, m, rfl⟩

/-- A vector in `relSpan d f` is a finite sum of generators. -/
private theorem exists_eq_sum_of_mem_relSpan {d : R} {ι : Type*} [Fintype ι] {f : ι → R}
    {u : ι → M} (hu : u ∈ relSpan d f) :
    ∃ (n : ℕ) (a : Fin n → ι → R) (m : Fin n → M),
      (∀ t, d ∣ ∑ i, f i * a t i) ∧ u = ∑ t, fun i ↦ a t i • m t := by
  obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.mp hu
  choose a ha m hm using fun t ↦ (g t).property
  refine ⟨n, a, fun t ↦ c t • m t, ha, ?_⟩
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [hm t]
  ext i
  simp [smul_comm (c t) (a t i)]

/-- The relation `∑ i, f i • u i = 0` holds on `relSpan 0 f`. -/
private theorem sum_smul_eq_zero_of_mem_relSpan_zero {ι : Type*} [Fintype ι] {f : ι → R}
    {u : ι → M} (hu : u ∈ relSpan 0 f) : ∑ i, f i • u i = 0 := by
  let φ : (ι → M) →ₗ[R] M := ∑ i, f i • LinearMap.proj i
  have hle : relSpan (M := M) 0 f ≤ LinearMap.ker φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, m, rfl⟩
    rw [zero_dvd_iff] at ha
    simp [φ, smul_smul, ← Finset.sum_smul, ha]
  simpa [φ] using hle hu

/-- **Flatness modulo `J`** for systems of relations: if `M ⧸ J M` is flat over `R ⧸ J` and `v`
solves the system of linear forms `f` modulo `J M`, then modulo `J M` it is a combination
`∑ t, A · t • Y t` of vectors `A · t : ι → R` solving the system modulo `J`. -/
theorem exists_sub_sum_smul_mem_of_sum_smul_mem {J : Ideal R}
    [Flat (R ⧸ J) (M ⧸ J • (⊤ : Submodule R M))] {ι κ : Type*} [Fintype ι] [Finite κ]
    (f : κ → ι → R) (v : ι → M) (hv : ∀ s, ∑ i, f s i • v i ∈ J • (⊤ : Submodule R M)) :
    ∃ (k : ℕ) (A : ι → Fin k → R) (Y : Fin k → M),
      (∀ i, v i - ∑ t, A i t • Y t ∈ J • (⊤ : Submodule R M)) ∧ ∀ s t, ∑ i, f s i * A i t ∈ J := by
  classical
  have := Fintype.ofFinite κ
  let Q := J • (⊤ : Submodule R M)
  have hmk (r : R) (m : M) : Ideal.Quotient.mk J r • Q.mkQ m = Q.mkQ (r • m) :=
    Module.Quotient.mk_smul_mk M J r m
  -- The reduction of `v` vanishes on the image of the reduced system, so it factors through a
  -- finite free module killing that image.
  let x : (ι → R ⧸ J) →ₗ[R ⧸ J] M ⧸ Q := Fintype.linearCombination _ fun i ↦ Q.mkQ (v i)
  let F : (κ → R ⧸ J) →ₗ[R ⧸ J] ι → R ⧸ J :=
    Fintype.linearCombination _ fun s i ↦ Ideal.Quotient.mk _ (f s i)
  have hxF : x ∘ₗ F = 0 := by
    refine LinearMap.pi_ext' fun s ↦ LinearMap.ext_ring ?_
    simp only [x, F, LinearMap.zero_comp, LinearMap.zero_apply, LinearMap.comp_apply,
      LinearMap.single_apply, Fintype.linearCombination_apply_single, one_smul]
    rw [Fintype.linearCombination_apply]
    simp_rw [hmk, ← map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hv s
  obtain ⟨k, a, y, hxa, haF⟩ := Flat.exists_factorization_of_comp_eq_zero_of_free hxF
  choose A hA using fun i t ↦ Ideal.Quotient.mk_surjective (a (Pi.single i 1) t)
  choose Y hY using fun t ↦ Q.mkQ_surjective (y (Finsupp.single t 1))
  refine ⟨k, A, Y, fun i ↦ ?_, fun s t ↦ ?_⟩
  · have hy (z : Fin k →₀ R ⧸ J) : y z = ∑ t, z t • y (Finsupp.single t 1) := by
      conv_lhs => rw [← Finsupp.univ_sum_single z]
      rw [map_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [← Finsupp.smul_single_one, map_smul]
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum]
    have hxi : Q.mkQ (v i) = x (Pi.single i 1) := by
      simp [x, Fintype.linearCombination_apply_single]
    rw [hxi, hxa, LinearMap.comp_apply, hy, sub_eq_zero]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← hmk, hA, hY]
  · have h0 : a (F (Pi.single s 1)) t = 0 := by
      rw [← LinearMap.comp_apply, haF, LinearMap.zero_apply, FunLike.coe_zero, Pi.zero_apply]
    rw [Fintype.linearCombination_apply_single, one_smul,
      pi_eq_sum_univ' fun i ↦ Ideal.Quotient.mk J (f s i), map_sum] at h0
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← h0]
    simp [hA]

variable {x : R}

/-- **Flatness modulo `x`** for systems of relations: if `M ⧸ x M` is flat over `R ⧸ (x)` and `v`
solves the system of linear forms `f` modulo `x M`, then `v` is a combination `∑ t, A · t • Y t`
of vectors `A · t : ι → R` solving the system modulo `x`, plus `x` times a vector. This is the
case `J = (x)` of `Module.Flat.exists_sub_sum_smul_mem_of_sum_smul_mem`. -/
theorem exists_eq_sum_smul_add_smul_of_sum_smul_mem
    [Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x M)] {ι κ : Type*} [Fintype ι] [Finite κ]
    (f : κ → ι → R) (v : ι → M) (hv : ∀ s, ∑ i, f s i • v i ∈ x • (⊤ : Submodule R M)) :
    ∃ (k : ℕ) (A : ι → Fin k → R) (Y : Fin k → M) (z : ι → M),
      (∀ i, v i = ∑ t, A i t • Y t + x • z i) ∧ ∀ s t, x ∣ ∑ i, f s i * A i t := by
  have : Flat (R ⧸ Ideal.span {x}) (M ⧸ Ideal.span {x} • (⊤ : Submodule R M)) :=
    .of_linearEquiv (QuotSMulTop.quotSpanSingletonSMulTopEquiv x M)
  have hx := Submodule.ideal_span_singleton_smul x (⊤ : Submodule R M)
  obtain ⟨k, A, Y, hA, hfA⟩ := exists_sub_sum_smul_mem_of_sum_smul_mem f v fun s ↦ hx ▸ hv s
  choose z hz using fun i ↦ (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hx ▸ hA i)
  refine ⟨k, A, Y, z, fun i ↦ ?_, fun s t ↦ Ideal.mem_span_singleton.mp (hfA s t)⟩
  rw [(hz i).2]
  abel

/-- **Flatness modulo `x`** in terms of relations: if `M ⧸ x M` is flat over `R ⧸ (x)` and
`∑ i, f i • v i ∈ x M`, then `v` is an `x`-related vector plus `x` times a vector. -/
private theorem exists_mem_relSpan_of_sum_smul_eq [Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x M)]
    {ι : Type*} [Fintype ι] (f : ι → R) (v : ι → M) {m₀ : M} (hv : ∑ i, f i • v i = x • m₀) :
    ∃ u ∈ relSpan x f, ∃ z : ι → M, v = u + x • z := by
  obtain ⟨k, A, Y, z, hvz, hfA⟩ := exists_eq_sum_smul_add_smul_of_sum_smul_mem (fun _ : Unit ↦ f)
    v fun _ ↦ hv ▸ Submodule.smul_mem_pointwise_smul _ _ _ trivial
  refine ⟨∑ t, fun i ↦ A i t • Y t, Submodule.sum_mem _ fun t _ ↦
    smul_mem_relSpan (hfA () t) _, z, ?_⟩
  ext i
  simp [hvz i]

/-- Substituting an `x`-related solution of the relation enlarged by `b` back into vectors
`fun i ↦ a t i • m t` with `∑ i, f i * a t i = x ^ N * b t` gives an `x ^ (N + 1)`-related
vector. -/
private theorem subst_mem_relSpan {ι : Type*} [Fintype ι] {n N : ℕ} {f : ι → R}
    {a : Fin n → ι → R} {b : Fin n → R} (hb : ∀ t, ∑ i, f i * a t i = x ^ N * b t)
    {U : ι ⊕ Fin n → M} (hU : U ∈ relSpan x (Sum.elim f b)) :
    (fun i ↦ ∑ t, a t i • U (Sum.inr t) + x ^ N • U (Sum.inl i)) ∈ relSpan (x ^ (N + 1)) f := by
  let Λ : (ι ⊕ Fin n → M) →ₗ[R] ι → M :=
    LinearMap.pi fun i ↦ ∑ t, a t i • LinearMap.proj (Sum.inr t) +
      x ^ N • LinearMap.proj (Sum.inl i)
  have hΛ (W : ι ⊕ Fin n → M) :
      Λ W = fun i ↦ ∑ t, a t i • W (Sum.inr t) + x ^ N • W (Sum.inl i) := by
    ext i
    simp [Λ]
  have hle : relSpan x (Sum.elim f b) ≤ (relSpan (M := M) (x ^ (N + 1)) f).comap Λ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨c, ⟨e, he⟩, w, rfl⟩
    have hΛc : Λ (fun s ↦ c s • w) =
        fun i ↦ (∑ t, a t i * c (Sum.inr t) + x ^ N * c (Sum.inl i)) • w := by
      ext i
      simp [hΛ, add_smul, Finset.sum_smul, mul_smul]
    simp only [SetLike.mem_coe, Submodule.mem_comap, hΛc]
    refine smul_mem_relSpan ⟨e, ?_⟩ w
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at he
    -- `∑ i, f i * (∑ t, a t i * c t + x ^ N * c i) = x ^ N * (∑ i, f i * c i + ∑ t, b t * c t)`
    have hfa : ∑ i, f i * (∑ t, a t i * c (Sum.inr t) + x ^ N * c (Sum.inl i)) =
        x ^ N * (∑ i, f i * c (Sum.inl i) + ∑ t, b t * c (Sum.inr t)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, ← mul_assoc, ← hb,
        Finset.sum_mul, mul_comm (f _) (x ^ N)]
      rw [Finset.sum_comm]
      abel
    rw [hfa, he, pow_succ, mul_assoc]
  simpa [hΛ] using hle hU

/-- **Flatness modulo `x ^ N`** in terms of relations: under the hypotheses of the criterion, if
`∑ i, f i • v i ∈ x ^ N M`, then `v` is an `x ^ N`-related vector plus `x ^ N` times a vector. -/
private theorem exists_mem_relSpan_pow_of_sum_smul_eq
    [Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x M)] (reg : IsSMulRegular M x) {ι : Type*}
    [Fintype ι] (f : ι → R) (N : ℕ) (v : ι → M) {m₀ : M} (hv : ∑ i, f i • v i = x ^ N • m₀) :
    ∃ u ∈ relSpan (x ^ N) f, ∃ z : ι → M, v = u + x ^ N • z := by
  induction N generalizing m₀ with
  | zero => exact ⟨0, zero_mem _, v, by simp⟩
  | succ N ih =>
  obtain ⟨u, hu, z, rfl⟩ := ih (m₀ := x • m₀) (by rw [hv, pow_succ, mul_smul])
  obtain ⟨n, a, m, ha, rfl⟩ := exists_eq_sum_of_mem_relSpan hu
  choose b hb using ha
  -- Dividing the relation by `x ^ N` gives a relation with the extra coefficients `b`.
  have hbm (t : Fin n) : x ^ N • b t • m t = ∑ i, f i • a t i • m t := by
    rw [smul_smul, ← hb, Finset.sum_smul]
    simp only [mul_smul]
  have hsum' : x ^ N • (∑ i, f i • z i + ∑ t, b t • m t) = x ^ N • (x • m₀) := by
    rw [smul_smul, ← pow_succ, ← hv]
    simp only [smul_add, Finset.smul_sum, hbm, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      Finset.sum_add_distrib, smul_comm (x ^ N) (f _)]
    rw [Finset.sum_comm]
    abel
  have hsum : ∑ i, f i • z i + ∑ t, b t • m t = x • m₀ := reg.pow N hsum'
  obtain ⟨U, hU, Z, hUZ⟩ := exists_mem_relSpan_of_sum_smul_eq (Sum.elim f b) (Sum.elim z m)
    (by simpa [Fintype.sum_sum_type] using hsum)
  -- Substitute `z = U ∘ inl + x • Z ∘ inl` and `m = U ∘ inr + x • Z ∘ inr` back.
  refine ⟨(fun i ↦ ∑ t, a t i • U (Sum.inr t) + x ^ N • U (Sum.inl i)) +
      ∑ t, fun i ↦ (x * a t i) • Z (Sum.inr t),
    add_mem (subst_mem_relSpan hb hU)
      (Submodule.sum_mem _ fun t _ ↦ smul_mem_relSpan ⟨b t, ?_⟩ _),
    fun i ↦ Z (Sum.inl i), ?_⟩
  · calc ∑ i, f i * (x * a t i) = x * ∑ i, f i * a t i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = x ^ (N + 1) * b t := by rw [hb, pow_succ]; ring
  · have hz (i : ι) : z i = U (Sum.inl i) + x • Z (Sum.inl i) := by
      simpa using congr_fun hUZ (Sum.inl i)
    have hm (t : Fin n) : m t = U (Sum.inr t) + x • Z (Sum.inr t) := by
      simpa using congr_fun hUZ (Sum.inr t)
    ext i
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, hz, hm, smul_add,
      Finset.sum_add_distrib, mul_smul, pow_succ', smul_comm x]
    abel

/-- Under the hypotheses of the criterion, for fixed `f` there is a single power of `x` past which
`x ^ N`-related vectors are `0`-related up to multiples of `x` (Artin–Rees); hence a solution `v`
of `∑ i, f i • v i = 0` is a `0`-related vector plus `x` times another solution. -/
private theorem exists_mem_relSpan_zero [IsNoetherianRing R]
    [Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x M)] (reg : IsSMulRegular M x) {ι : Type*}
    [Fintype ι] (f : ι → R) (v : ι → M) (hv : ∑ i, f i • v i = 0) :
    ∃ u ∈ relSpan 0 f, ∃ z : ι → M, ∑ i, f i • z i = 0 ∧ v = u + x • z := by
  obtain ⟨c, hc⟩ :=
    Ideal.exists_inf_pow_add_le_pow_smul (Ideal.span {x}) (Ideal.span (Set.range f))
  obtain ⟨u, hu, z, rfl⟩ := exists_mem_relSpan_pow_of_sum_smul_eq reg f (c + 1) v (m₀ := 0)
    (by rw [hv, smul_zero])
  -- Every `x ^ (c + 1)`-related vector is `0`-related up to a multiple of `x`.
  have hle : relSpan (M := M) (x ^ (c + 1)) f ≤ relSpan 0 f ⊔ x • ⊤ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, m, rfl⟩
    have hmem : ∑ i, f i * a i ∈ Ideal.span (Set.range f) ⊓ Ideal.span {x} ^ (1 + c) := by
      refine ⟨(Submodule.mem_span_range_iff_exists_fun R).mpr ⟨a, by simp [mul_comm]⟩, ?_⟩
      rw [add_comm, Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton.mpr ha
    replace hmem := hc 1 hmem
    rw [pow_one, smul_eq_mul, Ideal.mem_span_singleton_mul] at hmem
    obtain ⟨j, hj, hxj⟩ := hmem
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hj
    have hsplit : (fun i ↦ a i • m) = (fun i ↦ (a i - x * b i) • m) + x • fun i ↦ b i • m := by
      ext i
      simp [sub_smul, mul_smul]
    rw [hsplit]
    refine Submodule.add_mem_sup (smul_mem_relSpan (zero_dvd_iff.mpr ?_) m)
      (Submodule.smul_mem_pointwise_smul _ _ _ trivial)
    have hab : ∑ i, f i * (a i - x * b i) = ∑ i, f i * a i - x * ∑ i, b i • f i := by
      simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hab, hxj, sub_self]
  have hv' : u + x ^ (c + 1) • z ∈ relSpan 0 f ⊔ x • ⊤ := by
    refine add_mem (hle hu) (Submodule.mem_sup_right ?_)
    rw [pow_succ', mul_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
  obtain ⟨u₀, hu₀, w, hw, hsum⟩ := Submodule.mem_sup.mp hv'
  obtain ⟨z', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
  have h1 : ∑ i, f i • (u₀ + x • z') i = 0 := by rw [hsum]; exact hv
  simp only [Pi.add_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib,
    sum_smul_eq_zero_of_mem_relSpan_zero hu₀, zero_add] at h1
  have hz' : x • ∑ i, f i • z' i = x • 0 := by
    rw [Finset.smul_sum, smul_zero, ← h1]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm x (f i) (z' i)
  exact ⟨u₀, hu₀, z', reg hz', hsum.symm⟩

/-- **Successive approximation** in an `x`-adically complete module: if every vector satisfying
`P` is `fun i ↦ ∑ j, g j i • y j` plus `x` times another vector satisfying `P`, then every vector
satisfying `P` is exactly of the form `fun i ↦ ∑ j, g j i • L j`. -/
private theorem exists_eq_sum_smul_of_forall [IsAdicComplete (Ideal.span {x}) M] {ι κ : Type*}
    [Fintype κ] (g : κ → ι → R) (P : (ι → M) → Prop)
    (h : ∀ w, P w → ∃ (y : κ → M) (z : ι → M), P z ∧ w = (fun i ↦ ∑ j, g j i • y j) + x • z)
    {v : ι → M} (hv : P v) : ∃ L : κ → M, ∀ i, v i = ∑ j, g j i • L j := by
  choose Y Z hZ hYZ using h
  let s : ℕ → {w : ι → M // P w} := fun n ↦ (fun w ↦ ⟨Z w.val w.property,
    hZ w.val w.property⟩)^[n] ⟨v, hv⟩
  let y (n : ℕ) : κ → M := Y (s n).val (s n).property
  let S (N : ℕ) (j : κ) : M := ∑ n ∈ Finset.range N, x ^ n • y n j
  have hvS (N : ℕ) (i : ι) : v i = ∑ j, g j i • S N j + x ^ N • (s N).val i := by
    induction N with
    | zero => simp [S, s]
    | succ N ih =>
      have hs : (s (N + 1)).val = Z (s N).val (s N).property := by
        simp only [s, Function.iterate_succ_apply']
      rw [ih, congr_fun (hYZ (s N).val (s N).property) i, ← hs]
      simp only [S, y, Finset.sum_range_succ, Pi.add_apply, Pi.smul_apply, smul_add,
        Finset.smul_sum, Finset.sum_add_distrib, pow_succ, mul_smul, smul_comm (g _ i)]
      abel
  -- The partial sums `S N` converge coordinatewise.
  choose L hL using fun j ↦
    IsAdicComplete.exists_smodEq_sum_range (Ideal.mem_span_singleton_self x) (fun n ↦ y n j)
  refine ⟨L, fun i ↦ sub_eq_zero.mp <| IsHausdorff.haus (I := Ideal.span {x}) inferInstance _
    fun N ↦ SModEq.zero.mpr ?_⟩
  have : v i - ∑ j, g j i • L j = ∑ j, g j i • (S N j - L j) + x ^ N • (s N).val i := by
    rw [hvS N i]
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  rw [this]
  refine add_mem (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_of_tower_mem _ _
    (SModEq.sub_mem.mp (hL j N))) (Submodule.smul_mem_smul ?_ trivial)
  exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self x) N

end Flat

/-- **Flatness from flatness modulo one element, for adically complete modules** (Bhatt–Morrow–
Scholze, *Integral `p`-adic Hodge theory*, Remark 4.31). Let `R` be noetherian and `M` an
`x`-adically complete `R`-module on which `x` is a nonzerodivisor. If `M ⧸ x M` is flat over
`R ⧸ (x)`, then `M` is flat over `R`. -/
theorem Flat.of_flat_quotSMulTop_of_isAdicComplete [IsNoetherianRing R] {x : R}
    [IsAdicComplete (Ideal.span {x}) M] (reg : IsSMulRegular M x)
    [Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x M)] : Flat R M := by
  refine of_forall_isTrivialRelation fun {l f v} hv ↦ ?_
  -- The module of relations among the `f i` is finitely generated, say by `g 0, …, g (k - 1)`.
  let K : Submodule R (Fin l → R) := LinearMap.ker (Fintype.linearCombination R f)
  obtain ⟨k, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian K)
  have hgK (j : Fin k) : ∑ i, f i * g j i = 0 := by
    have : g j ∈ K := hg ▸ Submodule.subset_span ⟨j, rfl⟩
    simpa [K, Fintype.linearCombination_apply, mul_comm] using this
  let T : (Fin k → M) →ₗ[R] Fin l → M := LinearMap.pi fun i ↦ ∑ j, g j i • LinearMap.proj j
  have hT (w : Fin k → M) (i : Fin l) : T w i = ∑ j, g j i • w j := by simp [T]
  have hrelT : Flat.relSpan (M := M) 0 f ≤ LinearMap.range T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, m, rfl⟩
    have haK : a ∈ K := by simpa [K, Fintype.linearCombination_apply, mul_comm,
      zero_dvd_iff] using ha
    rw [← hg] at haK
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp haK
    refine ⟨fun j ↦ c j • m, funext fun i ↦ ?_⟩
    simp [hT, smul_smul, Finset.sum_smul, mul_comm]
  -- A solution is `T y` plus `x` times another solution; completeness sums the corrections.
  obtain ⟨L, hL⟩ := Flat.exists_eq_sum_smul_of_forall (x := x) g (fun w ↦ ∑ i, f i • w i = 0)
    (fun w hw ↦ by
      obtain ⟨u, hu, z, hz, rfl⟩ := Flat.exists_mem_relSpan_zero reg f w hw
      obtain ⟨y, rfl⟩ := hrelT hu
      exact ⟨y, z, hz, by ext i; simp [hT]⟩) hv
  exact ⟨k, fun i j ↦ g j i, L, hL, hgK⟩

/-- For a noetherian ring `R` and an `x`-adically complete `R`-module `M` on which `x` is a
nonzerodivisor, `M ⧸ x M` is flat over `R ⧸ (x)` if and only if `M` is flat over `R`. -/
theorem flat_quotSMulTop_iff_flat_of_isAdicComplete [IsNoetherianRing R] {x : R}
    [IsAdicComplete (Ideal.span {x}) M] (reg : IsSMulRegular M x) :
    Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x M) ↔ Flat R M :=
  ⟨fun _ ↦ Flat.of_flat_quotSMulTop_of_isAdicComplete reg, fun _ ↦ inferInstance⟩

/-! ### Flatness from flatness modulo every power of an ideal -/

section QuotientPow

variable {I : Ideal R}

/-- **Artin–Rees after tensoring with `M`.** Let `M` have flat reductions modulo every power of
`I` over a noetherian ring, and let `f` be a finite system of linear forms on `R ^ ι`, with
relation module generated by `g`. Then there is a shift `c` such that every solution of the
system modulo `I ^ (n + c) M` is, modulo `I ^ n M`, an `M`-combination of the generators `g`. -/
private theorem exists_sub_sum_smul_mem_of_forall_flat [IsNoetherianRing R]
    (hflat : ∀ n, Flat (R ⧸ I ^ n) (M ⧸ I ^ n • (⊤ : Submodule R M)))
    {ι κ : Type*} [Fintype ι] [Finite κ] (f : κ → ι → R) :
    ∃ (k : ℕ) (g : Fin k → ι → R) (c : ℕ), (∀ t s, ∑ i, f s i * g t i = 0) ∧
      ∀ (n : ℕ) (v : ι → M), (∀ s, ∑ i, f s i • v i ∈ I ^ (n + c) • (⊤ : Submodule R M)) →
        ∃ y : Fin k → M, ∀ i, v i - ∑ t, g t i • y t ∈ I ^ n • (⊤ : Submodule R M) := by
  let φ : (ι → R) →ₗ[R] κ → R := LinearMap.pi fun s ↦ ∑ i, f s i • LinearMap.proj i
  have hφ (a : ι → R) (s : κ) : φ a s = ∑ i, f s i * a i := by simp [φ]
  obtain ⟨k, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (LinearMap.ker φ))
  have hgker (t : Fin k) : g t ∈ LinearMap.ker φ := hg ▸ Submodule.subset_span ⟨t, rfl⟩
  obtain ⟨c, hc⟩ := TauCeti.ArtinRees.exists_controlled_lift I (LinearMap.range φ)
  refine ⟨k, g, c, fun t s ↦ by simpa [hφ] using congr_fun (LinearMap.mem_ker.mp (hgker t)) s,
    fun n v hv ↦ ?_⟩
  have := hflat (n + c)
  obtain ⟨k', A, Y, hvA, hfA⟩ := Flat.exists_sub_sum_smul_mem_of_sum_smul_mem f v hv
  -- Artin–Rees moves each solution `A · t` of the system modulo `I ^ (n + c)` to an exact
  -- solution, a combination of the `g`, at the cost of a correction `S t` of depth `n`.
  choose S hS hφS using fun t ↦ hc φ.rangeRestrict φ.surjective_rangeRestrict n
    ⟨φ fun i ↦ A i t, LinearMap.mem_range_self _ _⟩
    ((Pi.basisFun R κ).mem_smul_top_iff.mpr fun s ↦ by simpa [hφ] using hfA s t)
  have hker (t : Fin k') : (fun i ↦ A i t) - S t ∈ Submodule.span R (Set.range g) := by
    rw [hg, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact (congr_arg Subtype.val (hφS t)).symm
  choose C hC using fun t ↦ (Submodule.mem_span_range_iff_exists_fun R).mp (hker t)
  refine ⟨fun u ↦ ∑ t, C t u • Y t, fun i ↦ ?_⟩
  have hsum : ∑ u, g u i • ∑ t, C t u • Y t = ∑ t, (A i t - S t i) • Y t := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    simpa [mul_comm] using congr_fun (hC t) i
  have hsplit : v i - ∑ u, g u i • ∑ t, C t u • Y t =
      (v i - ∑ t, A i t • Y t) + ∑ t, S t i • Y t := by
    rw [hsum]
    simp only [sub_smul, Finset.sum_sub_distrib]
    abel
  rw [hsplit]
  refine add_mem (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_add_right n c))
    (hvA i)) (Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem_smul ?_ trivial)
  simpa using (Pi.basisFun R ι).mem_smul_top_iff.mp (hS t) i

/-- **Closedness of the combinations of `g`.** Let `M` be `I`-adically complete with flat
reductions modulo every power of `I` over a noetherian ring. A vector of `ι → M` which is, modulo
`I ^ n M` for every `n`, an `M`-combination of the vectors `g j : ι → R`, is such a
combination. -/
private theorem exists_eq_sum_smul_of_forall_exists_sub_mem [IsNoetherianRing R]
    [IsAdicComplete I M] (hflat : ∀ n, Flat (R ⧸ I ^ n) (M ⧸ I ^ n • (⊤ : Submodule R M)))
    {ι κ : Type*} [Finite ι] [Fintype κ] (g : κ → ι → R) (v : ι → M)
    (hv : ∀ n, ∃ y : κ → M, ∀ i, v i - ∑ j, g j i • y j ∈ I ^ n • (⊤ : Submodule R M)) :
    ∃ L : κ → M, ∀ i, v i = ∑ j, g j i • L j := by
  have := Fintype.ofFinite ι
  obtain ⟨k, h, c, hh, H⟩ := exists_sub_sum_smul_mem_of_forall_flat hflat fun i j ↦ g j i
  have hmono {m n : ℕ} (hmn : m ≤ n) :
      I ^ n • (⊤ : Submodule R M) ≤ I ^ m • ⊤ :=
    Submodule.smul_mono_left (Ideal.pow_le_pow_right hmn)
  choose y hy using fun n ↦ hv (n + c)
  -- Consecutive approximations differ by a combination of the relations `h` among the `g`,
  -- up to depth `n`.
  have hstep (n : ℕ) (i : ι) :
      ∑ j, g j i • (y (n + 1) j - y n j) ∈ I ^ (n + c) • (⊤ : Submodule R M) := by
    have e : ∑ j, g j i • (y (n + 1) j - y n j) =
        (v i - ∑ j, g j i • y n j) - (v i - ∑ j, g j i • y (n + 1) j) := by
      simp only [smul_sub, Finset.sum_sub_distrib]
      abel
    rw [e]
    exact sub_mem (hy n i) (hmono (by omega) (hy (n + 1) i))
  choose w hw using fun n ↦ H n _ (hstep n)
  -- Subtracting these combinations gives a Cauchy sequence with the same image.
  let Z (n : ℕ) (j : κ) : M := y n j - ∑ m ∈ Finset.range n, ∑ t, h t j • w m t
  have hgZ (n : ℕ) (i : ι) : ∑ j, g j i • Z n j = ∑ j, g j i • y n j := by
    have h0 (m : ℕ) : ∑ j, g j i • ∑ t, h t j • w m t = 0 := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun t _ ↦ by rw [← Finset.sum_smul, hh t i, zero_smul]
    have h1 : ∑ j, g j i • ∑ m ∈ Finset.range n, ∑ t, h t j • w m t = 0 := by
      calc _ = ∑ m ∈ Finset.range n, ∑ j, g j i • ∑ t, h t j • w m t := by
              simp only [Finset.smul_sum]
              exact Finset.sum_comm
        _ = 0 := Finset.sum_eq_zero fun m _ ↦ h0 m
    simp only [Z, smul_sub, Finset.sum_sub_distrib, h1, sub_zero]
  have hZ (n : ℕ) (j : κ) : Z (n + 1) j - Z n j ∈ I ^ n • (⊤ : Submodule R M) := by
    have e : Z (n + 1) j - Z n j = y (n + 1) j - y n j - ∑ t, h t j • w n t := by
      simp only [Z, Finset.sum_range_succ]
      abel
    exact e ▸ hw n j
  choose L hL using fun j ↦
    IsPrecomplete.exists_forall_sub_mem_of_succ_sub_mem (I := I) (u := (Z · j)) (hZ · j)
  refine ⟨L, fun i ↦ sub_eq_zero.mp <| IsHausdorff.haus (I := I) inferInstance _ fun n ↦ ?_⟩
  have e : v i - ∑ j, g j i • L j =
      (v i - ∑ j, g j i • y n j) + ∑ j, g j i • (Z n j - L j) := by
    simp only [smul_sub, Finset.sum_sub_distrib, hgZ]
    abel
  rw [SModEq.zero, e]
  exact add_mem (hmono (by omega) (hy n i)) (Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_of_tower_mem _ _ (hL j n))

/-- **Flatness from flatness modulo every power of an ideal, for adically complete modules.** Let
`R` be noetherian and `M` an `I`-adically complete `R`-module. If `M ⧸ I ^ n M` is flat over
`R ⧸ I ^ n` for every `n`, then `M` is flat over `R`. -/
theorem Flat.of_forall_flat_quotient_pow_of_isAdicComplete [IsNoetherianRing R]
    [IsAdicComplete I M] (hflat : ∀ n, Flat (R ⧸ I ^ n) (M ⧸ I ^ n • (⊤ : Submodule R M))) :
    Flat R M := by
  refine Flat.of_forall_isTrivialRelation fun {l f v} hv ↦ ?_
  -- The relations among the `f i` are generated by `g`; every solution `v` is approximately a
  -- combination of the `g`, hence exactly one by completeness.
  obtain ⟨k, g, c, hg, H⟩ := exists_sub_sum_smul_mem_of_forall_flat hflat fun (_ : Unit) ↦ f
  obtain ⟨L, hL⟩ := exists_eq_sum_smul_of_forall_exists_sub_mem hflat g v fun n ↦
    H n v fun _ ↦ hv ▸ zero_mem _
  exact ⟨k, fun i j ↦ g j i, L, hL, fun j ↦ hg j ()⟩

/-- For a noetherian ring `R` and an `I`-adically complete `R`-module `M`, `M` is flat over `R` if
and only if `M ⧸ I ^ n M` is flat over `R ⧸ I ^ n` for every `n`. -/
theorem flat_iff_forall_flat_quotient_pow_of_isAdicComplete [IsNoetherianRing R]
    [IsAdicComplete I M] :
    Flat R M ↔ ∀ n, Flat (R ⧸ I ^ n) (M ⧸ I ^ n • (⊤ : Submodule R M)) :=
  ⟨fun _ _ ↦ inferInstance, Flat.of_forall_flat_quotient_pow_of_isAdicComplete⟩

end QuotientPow

end Module
