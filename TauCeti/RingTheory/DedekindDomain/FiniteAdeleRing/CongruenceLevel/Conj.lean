/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.EntriesAndInv
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.NhdsBasis
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FiniteIndexIdeal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.DoubleCoset
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Conjugates of congruence levels in `GL_n(𝔸_f)`

For a Dedekind domain `R` with fraction field `K` and a finite index type `ι`, write `K(N)` for
the principal congruence level `IsDedekindDomain.FiniteAdeleRing.principalLevel K ι N` of an ideal
`N` of `R` in `GL_n(𝔸_f) = GL_ι(𝔸_f)`. For `N ≠ ⊥` it is open
(`IsDedekindDomain.FiniteAdeleRing.isOpen_principalLevel`), and conjugation by a fixed element is
continuous, so the elements that conjugation by `g` carries into `K(N)` form a neighbourhood of
`1`. As the levels `K(M)`, `M ≠ ⊥`, form a basis of neighbourhoods of `1`
(`IsDedekindDomain.FiniteAdeleRing.hasBasis_nhds_one_principalLevel`), and finitely many
neighbourhoods of `1` meet in one, a single level `K(M)` has all of finitely many conjugates
`g_k⁻¹ K(M) g_k` inside given levels `K(N_k)`.

For `GL₂`, the level `K₀(N M)` is the intersection of `K₀(M)` with its conjugate by `diag(1, t)`,
where `t` is an integral finite idele with ideal `N`. For `M = ⊤` this describes `K₀(N)` as the
intersection of `GL₂(Ô)` with a conjugate.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.comap_conj_principalLevel_mem_nhds`: for `N ≠ ⊥`, the
  preimage of `K(N)` under conjugation by `g` is a neighbourhood of `1`.
* `IsDedekindDomain.FiniteAdeleRing.exists_forall_map_conj_principalLevel_le`: for finitely many
  `g_k` and nonzero `N_k` there is `M ≠ ⊥` with `g_k⁻¹ K(M) g_k ≤ K(N_k)` for every `k`.
* `IsDedekindDomain.FiniteAdeleRing.exists_map_conj_principalLevel_le`: the case of one element.
* `IsDedekindDomain.FiniteAdeleRing.mul_transvectionUnit_mul_inv_mem_principalLevel`: the conjugate
  `k e_{ab}(t) k⁻¹` of an elementary matrix lies in `K(N)` if `t` lies in `r d² Ô`, where `r ∈ N`
  and `d` is a common denominator of the entries of `k` and `k⁻¹`.
* `IsDedekindDomain.FiniteAdeleRing.mackeySubgroup_diagonal_level0`:
  `K₀(M) ∩ g K₀(M) g⁻¹ = K₀(N M)` for `g = diag(1, t)` and `N` the ideal of `t`.

## References

* the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207 (`New.Variety.exists_level_conj_mem`).
-/

public section

open Filter Matrix Matrix.GeneralLinearGroup TauCeti Topology

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- For `N ≠ ⊥`, the elements `x` of `GL_n(𝔸_f)` with `g x g⁻¹ ∈ K(N)` form a neighbourhood of
`1`: `K(N)` is open and conjugation by `g` is continuous. -/
theorem comap_conj_principalLevel_mem_nhds (g : GL ι 𝔸ᶠ[R, K]) {N : Ideal R} (hN : N ≠ ⊥) :
    ((principalLevel K ι N).comap (MulAut.conj g).toMonoidHom : Set (GL ι 𝔸ᶠ[R, K])) ∈ 𝓝 1 := by
  have hc : Continuous fun x : GL ι 𝔸ᶠ[R, K] ↦ g * x * g⁻¹ := by fun_prop
  refine ((isOpen_principalLevel K ι hN).preimage hc).mem_nhds ?_
  simpa only [Set.mem_preimage, mul_one, mul_inv_cancel, SetLike.mem_coe] using
    one_mem (principalLevel K ι N)

/-- **A common level for finitely many conjugates.** For finitely many `g_k ∈ GL_n(𝔸_f)` and
nonzero ideals `N_k` of `R`, there is a nonzero ideal `M` with `g_k⁻¹ K(M) g_k ≤ K(N_k)` for
every `k`. -/
theorem exists_forall_map_conj_principalLevel_le {κ : Type*} [Finite κ]
    (g : κ → GL ι 𝔸ᶠ[R, K]) {N : κ → Ideal R} (hN : ∀ k, N k ≠ ⊥) :
    ∃ M : Ideal R, M ≠ ⊥ ∧ ∀ k,
      (principalLevel K ι M).map (MulAut.conj (g k)⁻¹).toMonoidHom ≤
        principalLevel K ι (N k) := by
  obtain ⟨M, hM, hsub⟩ := (hasBasis_nhds_one_principalLevel K ι).mem_iff.1
    (iInter_mem.2 fun k ↦ comap_conj_principalLevel_mem_nhds K (g k)⁻¹ (hN k))
  exact ⟨M, hM, fun k ↦ Subgroup.map_le_iff_le_comap.2 fun x hx ↦ Set.mem_iInter.1 (hsub hx) k⟩

/-- **A level inside a conjugate level.** For `g ∈ GL_n(𝔸_f)` and a nonzero ideal `N` of `R`,
there is a nonzero ideal `M` with `g⁻¹ K(M) g ≤ K(N)`. -/
theorem exists_map_conj_principalLevel_le (g : GL ι 𝔸ᶠ[R, K]) {N : Ideal R} (hN : N ≠ ⊥) :
    ∃ M : Ideal R, M ≠ ⊥ ∧
      (principalLevel K ι M).map (MulAut.conj g⁻¹).toMonoidHom ≤ principalLevel K ι N := by
  obtain ⟨M, hM, h⟩ := exists_forall_map_conj_principalLevel_le K (fun _ : Unit ↦ g) fun _ ↦ hN
  exact ⟨M, hM, h ()⟩

variable {K}

/-- **Conjugates of small elementary matrices.** Let `r ∈ N`, let `k ∈ GL_n(𝔸_f)` and let `d ∈ 𝔸_f`
be a common denominator of the entries of `k` and `k⁻¹`. Then the conjugate `k e_{ab}(t) k⁻¹` of an
elementary matrix lies in `K(N)` for all `t ∈ r d² Ô`. -/
theorem mul_transvectionUnit_mul_inv_mem_principalLevel {N : Ideal R} {r : R} (hr : r ∈ N)
    {k : GL ι 𝔸ᶠ[R, K]} {a b : ι} (hab : a ≠ b) {d : 𝔸ᶠ[R, K]}
    (hd : ∀ s, d * k.entriesAndInv s ∈ integralAdeles R K) {u : 𝔸ᶠ[R, K]}
    (hu : u ∈ integralAdeles R K) :
    k * transvectionUnit hab (algebraMap R 𝔸ᶠ[R, K] r * d ^ 2 * u) * k⁻¹ ∈
      principalLevel K ι N := by
  -- the entries of the conjugate differ from those of `1` by elements of `r Ô`
  have key {u : 𝔸ᶠ[R, K]} (hu : u ∈ integralAdeles R K) (i j : ι) :
      ∃ v ∈ integralAdeles R K, (k * transvectionUnit hab
        (algebraMap R 𝔸ᶠ[R, K] r * d ^ 2 * u) * k⁻¹).val i j =
          (1 : Matrix ι ι 𝔸ᶠ[R, K]) i j + algebraMap R 𝔸ᶠ[R, K] r * v := by
    refine ⟨_, mul_mem (mul_mem hu (hd (.inl (i, a)))) (hd (.inr (b, j))), ?_⟩
    rw [Units.val_mul, Units.val_mul, coe_transvectionUnit_eq_one_add_single,
      coe_mul_one_add_single_mul_inv]
    simp only [Matrix.add_apply, vecMulVec_apply, Pi.smul_apply, col_apply, row_apply, smul_eq_mul,
      entriesAndInv_inl, entriesAndInv_inr]
    ring
  have hint {u : 𝔸ᶠ[R, K]} (hu : u ∈ integralAdeles R K) (i j : ι) : (k * transvectionUnit hab
      (algebraMap R 𝔸ᶠ[R, K] r * d ^ 2 * u) * k⁻¹).val i j ∈ integralAdeles R K := by
    obtain ⟨v, hv, h⟩ := key hu i j
    rw [h, Matrix.one_apply]
    refine add_mem ?_ (mul_mem (Subalgebra.algebraMap_mem _ r) hv)
    split_ifs
    exacts [one_mem _, zero_mem _]
  refine mem_principalLevel_iff.2 ⟨hint hu, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, transvectionUnit_inv, ← mul_neg,
      ← mul_assoc]
    exact hint (neg_mem hu) i j
  · obtain ⟨v, hv, h⟩ := key hu i j
    convert Ideal.mul_mem_right ⟨v, hv⟩ _ (algebraMap_mem_completedIdeal (K := K) hr)
    refine Subtype.ext ?_
    have h1 : (((1 : Matrix ι ι (integralAdeles R K)) i j : integralAdeles R K) : 𝔸ᶠ[R, K]) =
        (1 : Matrix ι ι 𝔸ᶠ[R, K]) i j := by
      simp only [Matrix.one_apply]
      split_ifs <;> simp
    rw [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, Subalgebra.coe_algebraMap, h1]
    exact sub_eq_iff_eq_add'.2 h

/-- **`K₀(N M)` as an intersection of conjugates**: for an integral finite idele `t` with ideal `N`
and `g = diag(1, t)`, the level `K₀(M) ∩ g K₀(M) g⁻¹` is `K₀(N M)`. For `M = ⊤` this is
`GL₂(Ô) ∩ g GL₂(Ô) g⁻¹ = K₀(N)`. -/
theorem mackeySubgroup_diagonal_level0 (t : integralFiniteIdeles R K) (M : Ideal R) :
    mackeySubgroup (GeneralLinearGroup.diagonal ![1, (t : 𝔸ᶠ[R, K]ˣ)]) (level0 K M) (level0 K M) =
      level0 K ((toIntegralIdeal t : Ideal R) * M) := by
  have hval : (integralAdeles R K).val.toRingHom = algebraMap (integralAdeles R K) 𝔸ᶠ[R, K] :=
    RingHom.ext fun a ↦ (Algebra.algebraMap_ofSubsemiring_apply _ a).symm
  have hmul : completedIdeal K ((toIntegralIdeal t : Ideal R) * M) =
      completedIdeal K (toIntegralIdeal t : Ideal R) * completedIdeal K M := by
    simp only [completedIdeal_def, Ideal.map_mul]
  rw [level0_def, level0_def, hmul, completedIdeal_toIntegralIdeal, integralGL_def, hval]
  exact mackeySubgroup_diagonal_map_GL2K0 (Algebra.algebraMap_ofSubsemiring_apply _ _) _

end IsDedekindDomain.FiniteAdeleRing
