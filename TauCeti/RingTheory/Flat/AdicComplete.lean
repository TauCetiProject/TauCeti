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
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.Ideal.ArtinRees
import TauCeti.RingTheory.Ideal.Operations

/-!
# Flatness of adically complete modules from flatness modulo one element

Let `R` be a noetherian ring, `x ∈ R`, and `M` an `R`-module that is `x`-adically complete and on
which `x` is a nonzerodivisor. If `M ⧸ x M` is flat over `R ⧸ (x)`, then `M` is flat over `R`
(`Module.Flat.of_flat_quotSMulTop_of_isAdicComplete`), and conversely
(`Module.flat_quotSMulTop_iff_flat_of_isAdicComplete`).

Nothing is assumed of `M` beyond completeness and `x`-torsion-freeness: it need not be finite
over `R`, nor a module over any noetherian ring. This is the difference from the local criterion
`Module.Flat.of_flat_quotSMulTop`, which asks `M` to be a finite module over a noetherian
`R`-algebra in whose Jacobson radical `x` lies. For `x = p` the criterion reduces flatness of maps
such as `ℤ_p⟦T⟧ → A_inf` of integral `p`-adic Hodge theory to flatness modulo `p`; there
`A_inf = W(O_C♭)` is `p`-adically complete and `p`-torsion-free but far from noetherian. Nor is
`R` assumed complete or `x`-torsion-free.

Completeness cannot be dropped: for primes `p ≠ q`, the `ℤ`-module `ℤ ⧸ q` is `p`-torsion-free
and `(ℤ ⧸ q) ⧸ p = 0` is flat over `ℤ ⧸ p`, but `ℤ ⧸ q` is not flat over `ℤ`; it is not
`p`-adically separated. Regularity cannot be dropped either: `ℤ ⧸ p` is `p`-adically complete and
`(ℤ ⧸ p) ⧸ p` is flat over the field `ℤ ⧸ p`, but `ℤ ⧸ p` is not flat over `ℤ`.

## Implementation notes

The proof is elementary, through the equational criterion for flatness
(`Module.Flat.of_forall_isTrivialRelation`): a relation `∑ i, f i • v i = 0` in `M` must be shown
to come from relations `∑ i, f i * a i = 0` in `R`. Call `v : ι → M` *`d`-related to `f`* if it is
a sum of vectors `fun i ↦ a i • m` with `d ∣ ∑ i, f i * a i`.

* Flatness of `M ⧸ x M` writes any `v` with `∑ i, f i • v i ∈ x M` as an `x`-related vector plus
  `x` times another vector.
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

variable {x : R}

/-- **Flatness modulo `x`** in terms of relations: if `M ⧸ x M` is flat over `R ⧸ (x)` and
`∑ i, f i • v i ∈ x M`, then `v` is an `x`-related vector plus `x` times a vector. -/
private theorem exists_mem_relSpan_of_sum_smul_eq [Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x M)]
    {ι : Type*} [Fintype ι] (f : ι → R) (v : ι → M) {m₀ : M} (hv : ∑ i, f i • v i = x • m₀) :
    ∃ u ∈ relSpan x f, ∃ z : ι → M, v = u + x • z := by
  have hmk (r : R) (m : M) : Ideal.Quotient.mk (Ideal.span {x}) r •
      (x • (⊤ : Submodule R M)).mkQ m = (x • (⊤ : Submodule R M)).mkQ (r • m) :=
    IsTorsionBy.mk_smul (isTorsionBy_quotient_element_smul M x) r _
  have hrel : ∑ i, Ideal.Quotient.mk (Ideal.span {x}) (f i) •
      (x • (⊤ : Submodule R M)).mkQ (v i) = 0 := by
    simp_rw [hmk, ← map_sum, hv, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
  obtain ⟨k, a', y', hv', ha'⟩ := isTrivialRelation_of_sum_smul_eq_zero hrel
  choose a ha using fun i j ↦ Ideal.Quotient.mk_surjective (I := Ideal.span {x}) (a' i j)
  choose y hy using fun j ↦ Submodule.mkQ_surjective (x • (⊤ : Submodule R M)) (y' j)
  -- Each coordinate of `v - ∑ j, a · j • y j` dies in `M ⧸ x M`.
  have hdiff (i : ι) : v i - ∑ j, a i j • y j ∈ x • (⊤ : Submodule R M) := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum, sub_eq_zero]
    refine (hv' i).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [← hy j, ← ha i j, hmk]
  choose z hz using fun i ↦ (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hdiff i)
  refine ⟨∑ j, fun i ↦ a i j • y j, Submodule.sum_mem _ fun j _ ↦ smul_mem_relSpan ?_ _,
    fun i ↦ z i, ?_⟩
  · rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    simpa [ha] using ha' j
  · ext i
    simp [(hz i).2]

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
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [add_comm, Finset.sum_comm]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← mul_assoc, ← hb, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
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
  have hsum : ∑ i, f i • z i + ∑ t, b t • m t = x • m₀ := by
    refine (reg.pow N) ?_
    beta_reduce
    have hbm (t : Fin n) : x ^ N • b t • m t = ∑ i, f i • a t i • m t := by
      rw [smul_smul, ← hb, Finset.sum_smul]
      simp [mul_smul]
    rw [smul_smul, ← pow_succ, ← hv, smul_add, Finset.smul_sum, Finset.smul_sum]
    simp only [hbm, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_add,
      Finset.sum_add_distrib, Finset.smul_sum]
    rw [add_comm, Finset.sum_comm]
    simp [smul_comm (x ^ N)]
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
  refine ⟨u₀, hu₀, z', reg ?_, hsum.symm⟩
  have h1 : ∑ i, f i • (u₀ + x • z') i = 0 := by rw [hsum]; exact hv
  simp only [Pi.add_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib,
    sum_smul_eq_zero_of_mem_relSpan_zero hu₀, zero_add] at h1
  beta_reduce
  rw [Finset.smul_sum, smul_zero, ← h1]
  simp [smul_comm x]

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
  let S (N : ℕ) : κ → M := ∑ n ∈ Finset.range N, x ^ n • y n
  have hvS (N : ℕ) (i : ι) : v i = ∑ j, g j i • S N j + x ^ N • (s N).val i := by
    induction N with
    | zero => simp [S, s]
    | succ N ih =>
      rw [ih, congr_fun (hYZ (s N).val (s N).property) i]
      simp [S, s, y, Finset.sum_range_succ, Function.iterate_succ_apply', smul_add,
        Finset.sum_add_distrib, Finset.smul_sum, pow_succ, mul_smul, smul_comm (g _ i)]
      abel
  -- The partial sums `S N` converge coordinatewise.
  have hcauchy (j : κ) {m n : ℕ} (hmn : m ≤ n) :
      S m j ≡ S n j [SMOD (Ideal.span {x} ^ m • ⊤ : Submodule R M)] := by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih =>
      refine ih.trans (SModEq.sub_mem.mpr ?_)
      have : S n j - S (n + 1) j = -(x ^ n • y n j) := by
        simp [S, Finset.sum_range_succ]
      rw [this, neg_mem_iff]
      exact Submodule.smul_mem_smul (Ideal.pow_le_pow_right hmn
        (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self x) n)) trivial
  choose L hL using fun j ↦ IsPrecomplete.prec inferInstance (hcauchy j)
  refine ⟨L, fun i ↦ sub_eq_zero.mp <| IsHausdorff.haus (I := Ideal.span {x}) inferInstance _
    fun N ↦ SModEq.zero.mpr ?_⟩
  have : v i - ∑ j, g j i • L j = ∑ j, g j i • (S N j - L j) + x ^ N • (s N).val i := by
    rw [hvS N i]
    simp [smul_sub, Finset.sum_sub_distrib]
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

end Module
