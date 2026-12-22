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
  is unique as soon as a geometric Frobenius lift exists.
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
/-- The monodromy filtration of the shift on `Eⁿ`, read off from its Jordan-chain basis: in degree
`a` it is spanned by the `eᵢ` with `n - 1 - 2 i ≤ a`, that is by the pieces of weight at most
`1 - n + a`. -/
private theorem monodromyFiltration_finShift (hn : 0 < n) (a : ℤ) :
    (finShift E n).monodromyFiltration a = ⨆ k ≤ 1 - (n : ℤ) + a, specialGrading E n k := by
  let b := (Pi.basisFun E (Fin n)).reindex (Equiv.uniqueSigma fun _ : Unit ↦ Fin n).symm
  have hb (p : Σ _ : Unit, Fin n) : b p = Pi.single p.2 1 := by
    simp [b, Basis.reindex_apply, Equiv.uniqueSigma_apply]
  have hspan : (finShift E n).monodromyFiltration a =
      Submodule.span E (b '' {p | (n : ℤ) - 1 - 2 * (p.2 : ℕ) ≤ a}) := by
    rw [finShift_eq_chainShift, (b.jordanChainBasis fun _ ↦ hn).monodromyFiltration_eq_span,
      Basis.basis_jordanChainBasis]
    -- The chains of `Basis.jordanChainBasis` have length `n` by definition.
    rfl
  rw [hspan]
  refine le_antisymm (Submodule.span_le.2 ?_) (iSup₂_le fun k hk x hx ↦ ?_)
  · rintro _ ⟨p, hp, rfl⟩
    refine Submodule.mem_iSup_of_mem (-2 * (p.2 : ℤ)) (Submodule.mem_iSup_of_mem
      (by simp only [Set.mem_ofPred_eq] at hp; omega) (mem_specialGrading.2 fun j hj ↦ ?_))
    rw [hb, Pi.single_apply] at hj
    split_ifs at hj with h
    · rw [h]
    · exact absurd rfl hj
  · rw [Basis.mem_span_image]
    rintro p hp
    have := mem_specialGrading.1 hx p.2 (by simpa [b, Equiv.uniqueSigma_apply] using hp)
    simp only [Set.mem_ofPred_eq]
    omega

/-- For `q ≥ 2`, the special parameter `Sp(n)` is pure of weight `1 - n`: at a geometric
Frobenius lift the basis vector `eᵢ` has weight `-2 i` and spans the graded piece of degree
`n - 1 - 2 i` of the monodromy filtration. In particular `Sp(2)` is pure of weight `-1`, although
its Frobenius weights `0` and `-2` differ. -/
theorem isPure_special (hdeg : Continuous deg) (hq : (q : E) ≠ 0) (hq₁ : 1 < q) (n : ℕ) :
    (special q n hdeg hq).IsPure (1 - n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isPure_of_subsingleton _
  intro Φ hΦ
  rw [special_N, funext (monodromyFiltration_finShift hn)]
  have hφ (k : ℤ) :
      specialGrading E n k ≤ (specialGrading E n k).comap ((special q n hdeg hq).r Φ) :=
    fun x hx ↦ mem_specialGrading.2 fun i hi ↦ mem_specialGrading.1 hx i fun h ↦ by
      simp [h] at hi
  refine isGradedPure_biSup_le hφ fun k ↦ ?_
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
