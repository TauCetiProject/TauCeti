/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilNumber.GradedPure
public import TauCeti.RepresentationTheory.WeilDeligne.Special

/-!
# Pure Weil–Deligne parameters

Let `(V, r, N)` be a raw Weil–Deligne parameter (`TauCeti.WeilDeligneParameter`) of a group `W`
with arithmetic degree `deg`, over a field `E` of characteristic zero, with Frobenius scaling the
natural number `q`. A *geometric Frobenius lift* is an element `Φ` of degree `-1`; it satisfies
`r(Φ) N r(Φ)⁻¹ = q⁻¹ N`, so `N` lowers the weights of the eigenvalues of `r(Φ)` by `2`.
Following Deligne, the parameter is *pure of weight `w`* (`TauCeti.WeilDeligneParameter.IsPure`)
if for every geometric Frobenius lift `Φ` the eigenvalues of `r(Φ)` on the graded piece `grₐ` of
the monodromy filtration of `N`, centred at `0`, are Weil `q`-numbers of weight `w + a`. This is
the arithmetic notion: algebraicity and the absolute values of all complex conjugates are part of
the condition.

When `N = 0` the monodromy filtration has a single graded piece, in degree `0`, and purity of
weight `w` means that every geometric Frobenius lift is pure of weight `w` in the sense of
`TauCeti.IsPure`. In general the underlying Frobenius module of a pure parameter is not pure: the
special parameter `Sp(n)` (`TauCeti.WeilDeligneParameter.special`) has Frobenius weights
`0, -2, …, -2 (n - 1)` and is pure of weight `1 - n`, the eigenvector `eᵢ` of weight `-2 i`
spanning the graded piece of degree `n - 1 - 2 i`. Purity is invariant under isomorphism, and a
direct sum is pure of weight `w` exactly when both summands are.

## Main definitions

* `TauCeti.WeilDeligneParameter.IsPure D w`: every geometric Frobenius lift is pure of weight `w`
  on the graded pieces of the monodromy filtration of `N`.

## Main results

* `TauCeti.WeilDeligneParameter.IsPure.unique`: on a nonzero space, the weight of a pure parameter
  is unique.
* `TauCeti.WeilDeligneParameter.isPure_iff_of_N_eq_zero`: without monodromy, purity is purity
  of the geometric Frobenius lifts.
* `TauCeti.WeilDeligneParameter.Iso.isPure_iff`: purity is invariant under isomorphism.
* `TauCeti.WeilDeligneParameter.isPure_prod_iff`: a direct sum is pure of weight `w` exactly when
  both summands are.
* `TauCeti.WeilDeligneParameter.isPure_special`: for `q ≥ 2`, `Sp(n)` is pure of weight `1 - n`.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.6.
* R. Taylor, T. Yoshida, *Compatibility of local and global Langlands correspondences*, J. Amer.
  Math. Soc. 20 (2007), §1.
-/

public section

namespace TauCeti.WeilDeligneParameter

open Module

variable {E W V V' : Type*} [Field E] [Algebra ℚ E] [Group W] [TopologicalSpace W]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V] [AddCommGroup V'] [Module E V']
  [FiniteDimensional E V'] {deg : W →* Multiplicative ℤ} {q : ℕ} {w : ℤ}

/-- A raw Weil–Deligne parameter is **pure of weight `w`** if every geometric Frobenius lift `Φ`,
that is every element of degree `-1`, is pure of weight `w` on the graded pieces of the monodromy
filtration of `N`: the eigenvalues of `r(Φ)` on `grₐ` are Weil `q`-numbers of weight `w + a`
(Deligne, *Weil II*, §1.6). -/
def IsPure (D : WeilDeligneParameter E W V deg q) (w : ℤ) : Prop :=
  ∀ Φ : W, deg Φ = Multiplicative.ofAdd (-1) →
    IsGradedPure (q : ℝ) w D.N.monodromyFiltration (D.r Φ)

/-- Unfolded form of the definition of purity. -/
theorem isPure_iff {D : WeilDeligneParameter E W V deg q} :
    D.IsPure w ↔ ∀ Φ : W, deg Φ = Multiplicative.ofAdd (-1) →
      IsGradedPure (q : ℝ) w D.N.monodromyFiltration (D.r Φ) :=
  Iff.rfl

/-- A pure parameter of weight `w` is pure of weight `w` at every geometric Frobenius lift. -/
theorem IsPure.isGradedPure {D : WeilDeligneParameter E W V deg q} (h : D.IsPure w) {Φ : W}
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    IsGradedPure (q : ℝ) w D.N.monodromyFiltration (D.r Φ) :=
  h Φ hΦ

/-- A parameter on the zero space is pure of every weight. -/
@[simp]
theorem isPure_of_subsingleton [Subsingleton V] (D : WeilDeligneParameter E W V deg q) :
    D.IsPure w :=
  fun _ _ ↦ isGradedPure_of_subsingleton

/-- **The weight of a pure parameter is unique** on a nonzero space, as soon as there is a
geometric Frobenius lift. -/
theorem IsPure.unique [Nontrivial V] {D : WeilDeligneParameter E W V deg q} {w' : ℤ}
    (h : D.IsPure w) (h' : D.IsPure w') {Φ : W} (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    w = w' := by
  obtain ⟨d, hd⟩ := D.isNilpotent_N
  have hd' : D.N ^ (d + 1) = 0 := pow_eq_zero_of_le (Nat.le_succ d) hd
  exact (h Φ hΦ).unique (h' Φ hΦ) (a := -d - 1) (b := d) (by omega)
    (D.N.monodromyFiltration_eq_bot_of_le hd' le_rfl)
    (D.N.monodromyFiltration_eq_top_of_le hd' le_rfl)

/-- **Purity without monodromy.** If `N = 0`, the parameter is pure of weight `w` exactly when
every geometric Frobenius lift is pure of weight `w`. -/
theorem isPure_iff_of_N_eq_zero {D : WeilDeligneParameter E W V deg q} (hN : D.N = 0) :
    D.IsPure w ↔ ∀ Φ : W, deg Φ = Multiplicative.ofAdd (-1) → TauCeti.IsPure (q : ℝ) w (D.r Φ) := by
  rw [isPure_iff, hN]
  exact forall₂_congr fun _ _ ↦ isGradedPure_iff_isPure_of_eq_bot_of_eq_top
    (fun _ ↦ Module.End.monodromyFiltration_zero_eq_bot_of_neg)
    (fun _ ↦ Module.End.monodromyFiltration_zero_eq_top_of_nonneg)

/-- **Purity is invariant under isomorphism.** -/
theorem Iso.isPure_iff {D : WeilDeligneParameter E W V deg q}
    {D' : WeilDeligneParameter E W V' deg q} (f : Iso D D') : D.IsPure w ↔ D'.IsPure w := by
  have hconj : ∀ g : Module.End E V, ∀ g' : Module.End E V',
      f.toLinearEquiv.toLinearMap ∘ₗ g = g' ∘ₗ f.toLinearEquiv.toLinearMap →
        g' = f.toLinearEquiv.conj g := fun g g' h ↦ by
    ext v
    obtain ⟨u, rfl⟩ := f.toLinearEquiv.surjective v
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact (LinearMap.congr_fun h u).symm
  have hM : (f.toLinearEquiv.conj D.N).monodromyFiltration =
      fun a ↦ (D.N.monodromyFiltration a).map (f.toLinearEquiv : V →ₗ[E] V') :=
    funext (D.N.monodromyFiltration_conj f.toLinearEquiv)
  refine forall₂_congr fun Φ _ ↦ ?_
  rw [hconj _ _ (f.comp_r Φ), hconj _ _ f.comp_N, hM, isGradedPure_conj_iff]

/-- **Purity of a direct sum.** A direct sum of parameters is pure of weight `w` exactly when both
summands are. -/
@[simp]
theorem isPure_prod_iff {D : WeilDeligneParameter E W V deg q}
    {D' : WeilDeligneParameter E W V' deg q} :
    (D.prod D').IsPure w ↔ D.IsPure w ∧ D'.IsPure w := by
  simp only [isPure_iff, prod_N, prod_r, Representation.prod_apply, ← forall_and]
  rw [funext (D.N.monodromyFiltration_prodMap D'.N)]
  exact forall₂_congr fun _ _ ↦ isGradedPure_prodMap_iff

/-! ### The special parameters -/

section Special

variable {n : ℕ}

variable (E) in
omit [Algebra ℚ E] in
/-- The grading of `Eⁿ = Fin n → E` by the weights of `Sp(n)` at a geometric Frobenius lift: the
standard basis vector `eᵢ` has weight `-2 i`, so the piece of weight `k` consists of the vectors
supported on the coordinates `i` with `-2 i = k`. -/
private def specialGrading (n : ℕ) (k : ℤ) : Submodule E (Fin n → E) :=
  ⨅ (i : Fin n) (_ : -2 * (i : ℤ) ≠ k), LinearMap.ker (LinearMap.proj i)

omit [Algebra ℚ E] in
private theorem mem_specialGrading {k : ℤ} {x : Fin n → E} :
    x ∈ specialGrading E n k ↔ ∀ i : Fin n, x i ≠ 0 → -2 * (i : ℤ) = k := by
  simp only [specialGrading, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.coe_proj,
    Function.eval]
  exact forall_congr' fun i ↦
    ⟨fun h hx ↦ by_contra fun hk ↦ hx (h hk), fun h hk ↦ by_contra fun hx ↦ hk (h hx)⟩

omit [Algebra ℚ E] in
private theorem isInternal_specialGrading :
    DirectSum.IsInternal (specialGrading E n) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · refine iSupIndep_def.2 fun k ↦ disjoint_iff_inf_le.2 fun x ⟨hx, hx'⟩ ↦ ?_
    -- The other pieces vanish on the coordinates of weight `k`.
    have hle : ⨆ (j : ℤ) (_ : j ≠ k), specialGrading E n j ≤
        ⨅ (i : Fin n) (_ : -2 * (i : ℤ) = k), LinearMap.ker (LinearMap.proj i) :=
      iSup₂_le fun j hj y hy ↦ by
        simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.coe_proj, Function.eval]
        intro i hi
        by_contra hyi
        exact hj ((mem_specialGrading.1 hy i hyi).symm.trans hi)
    have hx'' := hle hx'
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.coe_proj, Function.eval]
      at hx''
    refine (Submodule.mem_bot E).2 (funext fun i ↦ ?_)
    by_contra hxi
    exact hxi (hx'' i (mem_specialGrading.1 hx i hxi))
  · refine eq_top_iff.2 fun x _ ↦ ?_
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem (-2 * (i : ℤ)) ?_
    refine mem_specialGrading.2 fun j hj ↦ ?_
    rw [Pi.single_apply] at hj
    split_ifs at hj with h
    · rw [h]
    · exact absurd rfl hj

omit [Algebra ℚ E] in
private theorem map_finShift_specialGrading_le (k : ℤ) :
    (specialGrading E n k).map (finShift E n) ≤ specialGrading E n (k - 2) := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_specialGrading.2 fun i hi ↦ ?_
  rw [finShift_apply] at hi
  split_ifs at hi with h
  · exact absurd rfl hi
  · have := mem_specialGrading.1 hx _ hi
    simp only at this
    omega

omit [Algebra ℚ E] in
private theorem specialGrading_le_map_finShift_pow (j : ℕ) :
    specialGrading E n (1 - n - j) ≤ (specialGrading E n (1 - n + j)).map (finShift E n ^ j) := by
  intro y hy
  rw [mem_specialGrading] at hy
  -- The coordinates of `y` below `j` vanish, so `y` is `x` shifted up by `j`.
  refine ⟨fun i ↦ if h : (i : ℕ) + j < n then y ⟨i + j, h⟩ else 0,
    mem_specialGrading.2 fun i hi ↦ ?_, funext fun m ↦ ?_⟩
  · split_ifs at hi with h
    · have := hy _ hi
      simp only [Nat.cast_add] at this
      omega
    · exact absurd rfl hi
  · rw [finShift_pow_apply]
    split_ifs with h₁ h₂
    · congr 1
      ext
      simp only
      omega
    · simp only at h₂
      omega
    · by_contra hym
      have := hy m (Ne.symm hym)
      omega

omit [Algebra ℚ E] in
private theorem disjoint_specialGrading_ker_finShift_pow (j : ℕ) :
    Disjoint (specialGrading E n (1 - n + j)) (LinearMap.ker (finShift E n ^ j)) := by
  refine disjoint_iff_inf_le.2 fun x ⟨hx, hNx⟩ ↦ (Submodule.mem_bot E).2 (funext fun i ↦ ?_)
  by_contra hxi
  have hi := mem_specialGrading.1 hx i hxi
  have hlt : (i : ℕ) + j < n := by omega
  have := congrFun (LinearMap.mem_ker.1 hNx) ⟨i + j, hlt⟩
  simp only [finShift_pow_apply, le_add_iff_nonneg_left, zero_le, ↓reduceDIte,
    add_tsub_cancel_right, Fin.eta, Pi.zero_apply] at this
  exact hxi this

/-- For `q ≥ 2`, the special parameter `Sp(n)` is pure of weight `1 - n`: at a geometric
Frobenius lift the basis vector `eᵢ` has weight `-2 i` and spans the graded piece of degree
`n - 1 - 2 i` of the monodromy filtration. In particular `Sp(2)` is pure of weight `-1`, although
its Frobenius weights `0` and `-2` differ. -/
theorem isPure_special (hdeg : Continuous deg) (hq : (q : E) ≠ 0) (hq₁ : 1 < q) (n : ℕ) :
    (special q n hdeg hq).IsPure (1 - n) := by
  intro Φ hΦ
  rw [special_N]
  have hφ (k : ℤ) :
      specialGrading E n k ≤ (specialGrading E n k).comap ((special q n hdeg hq).r Φ) :=
    fun x hx ↦ mem_specialGrading.2 fun i hi ↦ mem_specialGrading.1 hx i fun h ↦ by
      simp [h] at hi
  refine isGradedPure_monodromyFiltration_of_isInternal isInternal_specialGrading
    map_finShift_specialGrading_le (fun j ↦ specialGrading_le_map_finShift_pow j)
    disjoint_specialGrading_ker_finShift_pow hφ fun k ↦ ?_
  -- On the piece of weight `k`, the Frobenius lift is multiplication by `q ^ (k / 2)`.
  have hrestrict : ((special q n hdeg hq).r Φ).restrict (hφ k) =
      ((q : E) ^ (k / 2)) • (1 : Module.End E (specialGrading E n k)) := by
    refine LinearMap.ext fun x ↦ Subtype.ext (funext fun i ↦ ?_)
    simp only [LinearMap.restrict_apply, special_r_apply, hΦ, toAdd_ofAdd, LinearMap.smul_apply,
      one_apply_eq_self, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hxi : (x : Fin n → E) i = 0
    · simp [hxi]
    · have := mem_specialGrading.1 x.property i hxi
      rw [show k / 2 = -1 * (i : ℤ) by omega]
  rw [hrestrict]
  rcases Int.even_or_odd k with ⟨l, rfl⟩ | hodd
  · apply isPure_smul_one
    have := isWeilNumber_ratCast_zpow (K := E) (q := (q : ℚ)) (by exact_mod_cast hq₁) l
    rw [show l + l = 2 * l by ring, show 2 * l / 2 = l by omega]
    simpa using this
  · -- In odd weight the piece is zero.
    have : Subsingleton (specialGrading E n k) := by
      refine ⟨fun x y ↦ Subtype.ext (funext fun i ↦ ?_)⟩
      have hx := mem_specialGrading.1 x.property i
      have hy := mem_specialGrading.1 y.property i
      obtain ⟨m, rfl⟩ := hodd
      rw [show (x : Fin n → E) i = 0 by by_contra h; have := hx h; omega,
        show (y : Fin n → E) i = 0 by by_contra h; have := hy h; omega]
    exact TauCeti.isPure_of_subsingleton

end Special

end TauCeti.WeilDeligneParameter
