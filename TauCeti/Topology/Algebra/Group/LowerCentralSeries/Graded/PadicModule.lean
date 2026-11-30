/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Graded.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Subgroup

/-!
# The `ℤ_p`-bilinear graded bracket of a pro-`p` group

Let `G` be a pro-`p` group and `λ_n` the lower `q`-series of `G`, for any `q`. Each graded piece
`λ_n / λ_{n+1}` is an abelian pro-`p` group, hence carries a canonical `ℤ_p`-module structure.
Taking a `p`-adic power in either argument of a commutator acts on its class by the same `p`-adic
exponent, so the graded bracket is `ℤ_p`-bilinear.

## Main definitions

* `TauCeti.IsProP.gradedPieceModule`: the canonical `ℤ_p`-module structure on a graded piece.
* `TauCeti.IsProP.gradedPieceModule_def`: its identification with the canonical module on the
  underlying abelian pro-`p` quotient.

## Main results

* `TauCeti.IsProP.mk_padicPow_eq_of_pow_dvd_sub`: exponents congruent modulo `p ^ k` give
  the same power modulo the `k`-th term of the lower `p`-series;
  `TauCeti.IsProP.padicPow_mem_pLowerCentralSeries`: exponents divisible by `p ^ k` give powers in
  that term.
* `TauCeti.IsProP.gradedMk_padicPow`, `TauCeti.IsProP.gradedMkZero_padicPow`: a `p`-adic power
  becomes scalar multiplication on a graded piece.
* `TauCeti.IsProP.gradedMkZero_padicPow_eq_toZMod_smul`: in degree zero of the lower `p`-series
  the exponent acts through its residue modulo `p`.
* `TauCeti.IsProP.mk_commutatorElement_padicPow_left`,
  `TauCeti.IsProP.mk_commutatorElement_padicPow_right`: modulo `λ_{j+k+2}`, a `p`-adic power in
  either input of a commutator is the same power of the commutator.
* `TauCeti.IsProP.gradedBracket_padicPow_left`, `TauCeti.IsProP.gradedBracket_padicPow_right`:
  the same statements for classes in the graded pieces.
* `TauCeti.IsProP.gradedBracket_smul_left`, `TauCeti.IsProP.gradedBracket_smul_right`: the graded
  bracket is `ℤ_p`-linear in each variable.
* `TauCeti.IsProP.gradedMap_smul`: the graded map of a continuous homomorphism of pro-`p` groups
  is `ℤ_p`-linear.
* `TauCeti.IsProP.gradedBracket_gradedMkZero_padicPow_neg_add`: the brackets `[a^{-u}, b]` and
  `[a, b^u]` of degree-zero classes cancel.
* `TauCeti.IsProP.gradedMk_commutatorElement_inv_conj_padicPow_inv`: the commutator of the inverse
  of a conjugated `p`-adic power `c⁻¹ y ^ u c` with `x⁻¹` has class `u` times the graded bracket
  of the classes of `y` and `x`.

## References

* M. Lazard, *Sur les groupes nilpotents et les anneaux de Lie*, Ann. Sci. École Norm. Sup. 71
  (1954).
-/

public section

open Subgroup
open scoped commutatorElement

namespace TauCeti

universe u

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- In a pro-`p` group, exponents congruent modulo `p ^ k` give the same `p`-adic power
modulo the `k`-th term of the lower `p`-series. -/
theorem IsProP.mk_padicPow_eq_of_pow_dvd_sub (hG : IsProP p G) (g : G) (k : ℕ)
    {u v : ℤ_[p]} (huv : (p : ℤ_[p]) ^ k ∣ u - v) :
    QuotientGroup.mk' (pLowerCentralSeries p G k) (hG.padicPow g u) =
      QuotientGroup.mk' (pLowerCentralSeries p G k) (hG.padicPow g v) := by
  obtain ⟨a, ha⟩ := huv
  have hu : u = v + (p : ℤ_[p]) ^ k * a := by rw [← ha]; ring
  have hpk : g ^ p ^ k ∈ pLowerCentralSeries p G k := by
    simpa using pow_pow_mem_pLowerCentralSeries (mem_pLowerCentralSeries_zero p g) k
  have haq : QuotientGroup.mk' (pLowerCentralSeries p G k)
      (hG.padicPow (g ^ p ^ k) a) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (hG.padicPow_mem (isClosed_pLowerCentralSeries k) hpk a)
  rw [hu, hG.padicPow_add, hG.padicPow_mul, ← Nat.cast_pow, hG.padicPow_natCast,
    map_mul, haq, mul_one]

/-- In a pro-`p` group, a `p`-adic power whose exponent is divisible by `p ^ k` lies in the `k`-th
term of the lower `p`-series. -/
theorem IsProP.padicPow_mem_pLowerCentralSeries (hG : IsProP p G) (g : G) {k : ℕ} {u : ℤ_[p]}
    (hu : (p : ℤ_[p]) ^ k ∣ u) : hG.padicPow g u ∈ pLowerCentralSeries p G k := by
  have h := hG.mk_padicPow_eq_of_pow_dvd_sub g k (u := u) (v := 0) (by rwa [sub_zero])
  rwa [hG.padicPow_zero, map_one, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h

/-- The canonical `ℤ_p`-module structure on a graded piece of the lower `q`-series of a pro-`p`
group. It is the module structure on the abelian pro-`p` quotient `λ_n / λ_{n+1}`. -/
@[instance_reducible]
noncomputable def IsProP.gradedPieceModule (hG : IsProP p G) (q n : ℕ) :
    Module ℤ_[p] (gradedPiece q G n) :=
  ((hG.subgroup (pLowerCentralSeries q G n)).quotient
    ((pLowerCentralSeries q G (n + 1)).subgroupOf (pLowerCentralSeries q G n))).module

/-- The graded-piece module is the canonical module on its underlying abelian pro-`p` quotient. -/
theorem IsProP.gradedPieceModule_def (hG : IsProP p G) (q n : ℕ) :
    hG.gradedPieceModule q n =
      ((hG.subgroup (pLowerCentralSeries q G n)).quotient
        ((pLowerCentralSeries q G (n + 1)).subgroupOf (pLowerCentralSeries q G n))).module :=
  (rfl)

/-- In a pro-`p` group, the class of a `p`-adic power in a graded piece of the lower `q`-series is
the corresponding `ℤ_p`-scalar multiple. -/
@[simp]
theorem IsProP.gradedMk_padicPow (hG : IsProP p G) {q n : ℕ}
    (x : pLowerCentralSeries q G n) (u : ℤ_[p]) :
    letI := hG.gradedPieceModule q n
    gradedMk q G n
        ⟨hG.padicPow (x : G) u, hG.padicPow_mem (isClosed_pLowerCentralSeries n) x.property u⟩ =
      u • gradedMk q G n x := by
  let R := pLowerCentralSeries q G n
  let N := (pLowerCentralSeries q G (n + 1)).subgroupOf R
  let hR : IsProP p R := hG.subgroup R
  let xuR : R := ⟨hG.padicPow (x : G) u, hG.padicPow_mem (isClosed_pLowerCentralSeries n) x.property
      u⟩
  have hpow : hR.padicPow x u = xuR := by
    apply Subtype.ext
    exact hR.map_padicPow hG R.subtype continuous_subtypeVal x u
  let _ : Module ℤ_[p] (gradedPiece q G n) := hG.gradedPieceModule q n
  rw [gradedMk_def, gradedMk_def]
  -- Expose the subgroup quotient underlying the sealed graded class map.
  change Additive.ofMul (QuotientGroup.mk xuR : R ⧸ N) =
    u • Additive.ofMul (QuotientGroup.mk x : R ⧸ N)
  rw [← hpow]
  exact hR.ofMul_mk_padicPow_quotient N x u

/-- In a pro-`p` group, the degree-zero class of a `p`-adic power is the corresponding
`ℤ_p`-scalar multiple. -/
@[simp]
theorem IsProP.gradedMkZero_padicPow (hG : IsProP p G) (q : ℕ) (x : G) (u : ℤ_[p]) :
    letI := hG.gradedPieceModule q 0
    gradedMkZero q G (hG.padicPow x u) = u • gradedMkZero q G x := by
  simpa only [gradedMk_zero] using hG.gradedMk_padicPow ⟨x, mem_pLowerCentralSeries_zero q x⟩ u

/-- In a pro-`p` group, the degree-zero class of a `p`-adic power in the lower `p`-series is the
multiple of the class of the base by the residue of the exponent modulo `p`, for the canonical
`ZMod p`-module structure on `gr_0(G)`. -/
theorem IsProP.gradedMkZero_padicPow_eq_toZMod_smul (hG : IsProP p G) (x : G) (u : ℤ_[p]) :
    gradedMkZero p G (hG.padicPow x u) = PadicInt.toZMod u • gradedMkZero p G x := by
  -- The exponent is congruent modulo `p` to the natural number representing its residue.
  have hdvd : (p : ℤ_[p]) ^ 1 ∣ u - ((PadicInt.toZMod u).val : ℤ_[p]) := by
    rw [pow_one, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val,
      sub_self]
  have hmk := hG.mk_padicPow_eq_of_pow_dvd_sub x 1 hdvd
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, ← gradedMkZero_eq_gradedMkZero_iff,
    hG.padicPow_natCast, gradedMkZero_pow] at hmk
  rw [hmk, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

/-- Modulo `λ_{j+k+2}`, taking a `p`-adic power in the left input of a commutator is the same
as taking that power of the commutator. -/
theorem IsProP.mk_commutatorElement_padicPow_left (hG : IsProP p G) {q j k : ℕ}
    (x : pLowerCentralSeries q G j) (y : pLowerCentralSeries q G k) (u : ℤ_[p]) :
    ((⁅hG.padicPow (x : G) u, (y : G)⁆ : G) :
        G ⧸ pLowerCentralSeries q G (j + k + 1 + 1)) =
      ((hG.padicPow ⁅(x : G), (y : G)⁆ u : G) :
        G ⧸ pLowerCentralSeries q G (j + k + 1 + 1)) := by
  let N := pLowerCentralSeries q G (j + k + 1 + 1)
  have hpow (z : G) : Continuous fun a : ℤ_[p] ↦ hG.padicPow z a :=
    hG.continuous_padicPow.comp (continuous_id.prodMk continuous_const)
  have hleft : Continuous fun a : ℤ_[p] ↦
      ((⁅hG.padicPow (x : G) a, (y : G)⁆ : G) : G ⧸ N) := by
    apply QuotientGroup.continuous_mk.comp
    have hxy : Continuous fun a : ℤ_[p] ↦ hG.padicPow (x : G) a * (y : G) :=
      (hpow x).mul continuous_const
    have hxyx : Continuous fun a : ℤ_[p] ↦
        hG.padicPow (x : G) a * (y : G) * (hG.padicPow (x : G) a)⁻¹ :=
      hxy.mul (hpow x).inv
    exact (hxyx.mul continuous_const).congr fun _ ↦ rfl
  rw [hG.mk_padicPow_quotient N]
  refine (hG.quotient N).eq_padicPow_of_continuous hleft (fun n ↦ ?_) u
  rw [hG.padicPow_natCast]
  have hcomm : Commute ((x : G) : G ⧸ N)
      ⁅((x : G) : G ⧸ N), ((y : G) : G ⧸ N)⁆ := by
    simpa only [← QuotientGroup.mk'_apply, map_commutatorElement] using
      commute_mk_of_mem_pLowerCentralSeries (commutator_mem_pLowerCentralSeries x.property
          y.property) (x : G)
  -- Restate coercions as the quotient homomorphism so its map lemmas apply.
  change QuotientGroup.mk' N ⁅(x : G) ^ n, (y : G)⁆ =
    QuotientGroup.mk' N ⁅(x : G), (y : G)⁆ ^ n
  rw [map_commutatorElement, map_pow]
  exact (hcomm.commutatorElement_pow_left n).symm

/-- Modulo `λ_{j+k+2}`, taking a `p`-adic power in the right input of a commutator is the same
as taking that power of the commutator. -/
theorem IsProP.mk_commutatorElement_padicPow_right (hG : IsProP p G) {q j k : ℕ}
    (x : pLowerCentralSeries q G j) (y : pLowerCentralSeries q G k) (u : ℤ_[p]) :
    ((⁅(x : G), hG.padicPow (y : G) u⁆ : G) :
        G ⧸ pLowerCentralSeries q G (j + k + 1 + 1)) =
      ((hG.padicPow ⁅(x : G), (y : G)⁆ u : G) :
        G ⧸ pLowerCentralSeries q G (j + k + 1 + 1)) := by
  let N := pLowerCentralSeries q G (j + k + 1 + 1)
  have hpow (z : G) : Continuous fun a : ℤ_[p] ↦ hG.padicPow z a :=
    hG.continuous_padicPow.comp (continuous_id.prodMk continuous_const)
  have hleft : Continuous fun a : ℤ_[p] ↦
      ((⁅(x : G), hG.padicPow (y : G) a⁆ : G) : G ⧸ N) := by
    apply QuotientGroup.continuous_mk.comp
    have hxy : Continuous fun a : ℤ_[p] ↦ (x : G) * hG.padicPow (y : G) a :=
      continuous_const.mul (hpow y)
    have hxyx : Continuous fun a : ℤ_[p] ↦
        (x : G) * hG.padicPow (y : G) a * (x : G)⁻¹ :=
      hxy.mul continuous_const
    exact (hxyx.mul (hpow y).inv).congr fun _ ↦ rfl
  rw [hG.mk_padicPow_quotient N]
  refine (hG.quotient N).eq_padicPow_of_continuous hleft (fun n ↦ ?_) u
  rw [hG.padicPow_natCast]
  have hcomm : Commute ((y : G) : G ⧸ N)
      ⁅((x : G) : G ⧸ N), ((y : G) : G ⧸ N)⁆ := by
    simpa only [← QuotientGroup.mk'_apply, map_commutatorElement] using
      commute_mk_of_mem_pLowerCentralSeries (commutator_mem_pLowerCentralSeries x.property
          y.property) (y : G)
  -- Restate coercions as the quotient homomorphism so its map lemmas apply.
  change QuotientGroup.mk' N ⁅(x : G), (y : G) ^ n⁆ =
    QuotientGroup.mk' N ⁅(x : G), (y : G)⁆ ^ n
  rw [map_commutatorElement, map_pow]
  exact (hcomm.commutatorElement_pow_right n).symm

/-- Taking a `p`-adic power in the first argument of the graded bracket takes the same power of
the bracket class. This is `ℤ_p`-linearity in the first variable on representatives. -/
theorem IsProP.gradedBracket_padicPow_left (hG : IsProP p G) {q j k : ℕ}
    (x : pLowerCentralSeries q G j) (y : pLowerCentralSeries q G k) (u : ℤ_[p]) :
    gradedBracket q G j k
        (gradedMk q G j
          ⟨hG.padicPow (x : G) u, hG.padicPow_mem (isClosed_pLowerCentralSeries j) x.property u⟩)
        (gradedMk q G k y) =
      gradedMk q G (j + k + 1)
        ⟨hG.padicPow ⁅(x : G), (y : G)⁆ u, hG.padicPow_mem (isClosed_pLowerCentralSeries _)
          (commutator_mem_pLowerCentralSeries x.property y.property) u⟩ := by
  rw [gradedBracket_gradedMk, gradedMk_eq_gradedMk_iff]
  exact hG.mk_commutatorElement_padicPow_left x y u

/-- Taking a `p`-adic power in the second argument of the graded bracket takes the same power of
the bracket class. This is `ℤ_p`-linearity in the second variable on representatives. -/
theorem IsProP.gradedBracket_padicPow_right (hG : IsProP p G) {q j k : ℕ}
    (x : pLowerCentralSeries q G j) (y : pLowerCentralSeries q G k) (u : ℤ_[p]) :
    gradedBracket q G j k (gradedMk q G j x)
        (gradedMk q G k
          ⟨hG.padicPow (y : G) u, hG.padicPow_mem (isClosed_pLowerCentralSeries k) y.property u⟩) =
      gradedMk q G (j + k + 1)
        ⟨hG.padicPow ⁅(x : G), (y : G)⁆ u, hG.padicPow_mem (isClosed_pLowerCentralSeries _)
          (commutator_mem_pLowerCentralSeries x.property y.property) u⟩ := by
  rw [gradedBracket_gradedMk, gradedMk_eq_gradedMk_iff]
  exact hG.mk_commutatorElement_padicPow_right x y u

/-- The graded bracket of a pro-`p` group is `ℤ_p`-linear in its first argument. -/
theorem IsProP.gradedBracket_smul_left (hG : IsProP p G) {q j k : ℕ} (u : ℤ_[p])
    (x : gradedPiece q G j) (y : gradedPiece q G k) :
    letI := hG.gradedPieceModule q j
    letI := hG.gradedPieceModule q k
    letI := hG.gradedPieceModule q (j + k + 1)
    gradedBracket q G j k (u • x) y = u • gradedBracket q G j k x y := by
  let _ : Module ℤ_[p] (gradedPiece q G j) := hG.gradedPieceModule q j
  let _ : Module ℤ_[p] (gradedPiece q G k) := hG.gradedPieceModule q k
  let _ : Module ℤ_[p] (gradedPiece q G (j + k + 1)) := hG.gradedPieceModule q (j + k + 1)
  obtain ⟨x, rfl⟩ := gradedMk_surjective j x
  obtain ⟨y, rfl⟩ := gradedMk_surjective k y
  rw [← hG.gradedMk_padicPow x u, hG.gradedBracket_padicPow_left x y u,
    gradedBracket_gradedMk]
  exact hG.gradedMk_padicPow ⟨_, commutator_mem_pLowerCentralSeries x.property y.property⟩ u

/-- The graded bracket of a pro-`p` group is `ℤ_p`-linear in its second argument. -/
theorem IsProP.gradedBracket_smul_right (hG : IsProP p G) {q j k : ℕ} (u : ℤ_[p])
    (x : gradedPiece q G j) (y : gradedPiece q G k) :
    letI := hG.gradedPieceModule q j
    letI := hG.gradedPieceModule q k
    letI := hG.gradedPieceModule q (j + k + 1)
    gradedBracket q G j k x (u • y) = u • gradedBracket q G j k x y := by
  let _ : Module ℤ_[p] (gradedPiece q G j) := hG.gradedPieceModule q j
  let _ : Module ℤ_[p] (gradedPiece q G k) := hG.gradedPieceModule q k
  let _ : Module ℤ_[p] (gradedPiece q G (j + k + 1)) := hG.gradedPieceModule q (j + k + 1)
  obtain ⟨x, rfl⟩ := gradedMk_surjective j x
  obtain ⟨y, rfl⟩ := gradedMk_surjective k y
  rw [← hG.gradedMk_padicPow y u, hG.gradedBracket_padicPow_right x y u,
    gradedBracket_gradedMk]
  exact hG.gradedMk_padicPow ⟨_, commutator_mem_pLowerCentralSeries x.property y.property⟩ u

/-- The graded map of a continuous homomorphism of pro-`p` groups is `ℤ_p`-linear on every graded
piece, because continuous homomorphisms commute with `p`-adic powers. -/
theorem IsProP.gradedMap_smul {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] (hG : IsProP p G) (hH : IsProP p H)
    (f : G →* H) (hf : Continuous f) {q n : ℕ} (u : ℤ_[p]) (z : gradedPiece q G n) :
    letI := hG.gradedPieceModule q n
    letI := hH.gradedPieceModule q n
    gradedMap q f hf n (u • z) = u • gradedMap q f hf n z := by
  let _ : Module ℤ_[p] (gradedPiece q G n) := hG.gradedPieceModule q n
  let _ : Module ℤ_[p] (gradedPiece q H n) := hH.gradedPieceModule q n
  obtain ⟨x, rfl⟩ := gradedMk_surjective n z
  rw [← hG.gradedMk_padicPow, gradedMap_gradedMk, gradedMap_gradedMk, ← hH.gradedMk_padicPow]
  exact congrArg _ (Subtype.ext (hG.map_padicPow hH f hf x u))

/-- **The brackets `[a^{-u}, b]` and `[a, b^u]` of degree-zero classes cancel**: both are the
`p`-adic power, with opposite exponents, of the class of the commutator `⁅a, b⁆`. -/
theorem IsProP.gradedBracket_gradedMkZero_padicPow_neg_add (hG : IsProP p G) (q : ℕ) (a b : G)
    (u : ℤ_[p]) :
    gradedBracket q G 0 0 (gradedMkZero q G (hG.padicPow a (-u))) (gradedMkZero q G b) +
      gradedBracket q G 0 0 (gradedMkZero q G a) (gradedMkZero q G (hG.padicPow b u)) = 0 := by
  let _ : Module ℤ_[p] (gradedPiece q G 0) := hG.gradedPieceModule q 0
  let _ : Module ℤ_[p] (gradedPiece q G (0 + 0 + 1)) := hG.gradedPieceModule q (0 + 0 + 1)
  rw [hG.gradedMkZero_padicPow, hG.gradedMkZero_padicPow, hG.gradedBracket_smul_left,
    hG.gradedBracket_smul_right, neg_smul, neg_add_cancel]

/-- The class of the commutator of the inverse of a conjugated `p`-adic power `c⁻¹ y ^ u c` with
the inverse of `x ∈ λ_m` is `u` times the graded bracket of the classes of `y` and `x`. -/
theorem IsProP.gradedMk_commutatorElement_inv_conj_padicPow_inv (hG : IsProP p G) {q m : ℕ}
    (y c : G) (x : pLowerCentralSeries q G m) (u : ℤ_[p]) :
    letI := hG.gradedPieceModule q (0 + m + 1)
    gradedMk q G (0 + m + 1)
        ⟨⁅(c⁻¹ * hG.padicPow y u * c)⁻¹, ((x⁻¹ : pLowerCentralSeries q G m) : G)⁆,
          commutator_mem_pLowerCentralSeries
            (mem_pLowerCentralSeries_zero q (c⁻¹ * hG.padicPow y u * c)⁻¹) x⁻¹.property⟩ =
      u • gradedBracket q G 0 m (gradedMkZero q G y) (gradedMk q G m x) := by
  let _ : Module ℤ_[p] (gradedPiece q G 0) := hG.gradedPieceModule q 0
  let _ : Module ℤ_[p] (gradedPiece q G m) := hG.gradedPieceModule q m
  let _ : Module ℤ_[p] (gradedPiece q G (0 + m + 1)) := hG.gradedPieceModule q (0 + m + 1)
  rw [← gradedBracket_gradedMkZero_gradedMk]
  simp only [gradedMkZero_inv, gradedMkZero_conj, hG.gradedMkZero_padicPow,
    gradedMk_inv, map_neg, AddMonoidHom.neg_apply, neg_neg, hG.gradedBracket_smul_left]

end TauCeti
