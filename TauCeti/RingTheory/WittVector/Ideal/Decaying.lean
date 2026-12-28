/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ideal.Basic
import TauCeti.RingTheory.MvPolynomial.Ideal.Pow
import TauCeti.RingTheory.WittVector.Isobaric

/-!
# Witt vectors with coordinates tending to zero

For an ideal `𝔞` of a commutative ring `R`, Zink's ideal `W^(𝔞) ⊆ W(R)` (Zink writes `W` with a
hat) (`WittVector.decayingIdeal p 𝔞`) consists of the Witt vectors whose coordinates lie in `𝔞` and
tend to zero for the `𝔞`-adic topology: for every `m`, all but finitely many coordinates lie in
`𝔞 ^ m`. It is contained in the Witt ideal `W(𝔞)` of Witt vectors with all coordinates in `𝔞`
(`WittVector.decayingIdeal_le_ideal`). For a complete local ring `R` with maximal ideal `𝔪` and
perfect residue field `k`, `W^(𝔪)` is the kernel of the reduction `W^(R) → W(k)` of Zink's
coefficient ring `W^(R) = W(k) ⊕ W^(𝔪)`, the coefficient ring of Dieudonné displays.

That `W^(𝔞)` is closed under the ring operations of `W(R)` is not a coordinatewise matter. It
rests on the isobaricity of the Witt polynomials (`TauCeti.RingTheory.WittVector.Isobaric`): when
the `j`-th coordinate has weight `p ^ j`, the `n`-th coordinate of a sum is isobaric of weight
`p ^ n`, and so is the `n`-th coordinate of a product in the coordinates of either factor. A
monomial of weight `p ^ n` in coordinates `x_j ∈ 𝔞` with `j ≤ r` has degree at least `p ^ (n - r)`,
so it lies in `𝔞 ^ m` for `n` large, and a monomial involving a coordinate `x_j` with `j > r` lies
in `𝔞 ^ m` once all such coordinates do. Hence `W^(𝔞)` is an ideal of `W(R)`, not only of `W(𝔞)`,
and the Frobenius preserves it (`WittVector.frobenius_mem_decayingIdeal`); so does the
Verschiebung, which shifts the coordinates (`WittVector.verschiebung_mem_decayingIdeal_iff`).

When `𝔞` is nilpotent, `W^(𝔞)` consists of the Witt vectors with coordinates in `𝔞` of which only
finitely many are nonzero (`WittVector.mem_decayingIdeal_iff_of_isNilpotent`). In general, a Witt
vector lies in `W^(𝔞)` exactly when its reduction modulo every power `𝔞 ^ m` lies in the
corresponding ideal of `R ⧸ 𝔞 ^ m`, in which `𝔞` becomes nilpotent
(`WittVector.mem_decayingIdeal_iff_forall_map_mk`). For instance over `k[ε] ⧸ (ε ^ 2)`, a Witt
vector whose coordinates are all `ε` lies in `W((ε))` but not in `W^((ε))`.

## Main definitions

* `WittVector.decayingIdeal p 𝔞`: the ideal `W^(𝔞)` of Witt vectors with coordinates in `𝔞`
  tending to zero `𝔞`-adically.

## Main results

* `WittVector.mem_decayingIdeal_iff`: the defining description of `W^(𝔞)`.
* `WittVector.frobenius_mem_decayingIdeal`, `WittVector.verschiebung_mem_decayingIdeal_iff`,
  `WittVector.teichmuller_mem_decayingIdeal_iff`: stability under Frobenius, Verschiebung and
  Teichmüller lifts of elements of `𝔞`.
* `WittVector.map_mem_decayingIdeal`: functoriality along ring maps carrying `𝔞` into `𝔟`.
* `WittVector.mem_decayingIdeal_iff_of_isNilpotent`: for nilpotent `𝔞`, `W^(𝔞)` consists of the
  Witt vectors in `W(𝔞)` with finitely many nonzero coordinates.
* `WittVector.mem_decayingIdeal_iff_forall_map_mk`: membership in `W^(𝔞)` is detected modulo the
  powers of `𝔞`.

## References

* T. Zink, *The display of a formal p-divisible group*, Astérisque 278 (2002), §1.
* E. Lau, *Relations between Dieudonné displays and crystalline Dieudonné theory*, Algebra Number
  Theory 8 (2014), §1B.
-/

public section

noncomputable section

namespace WittVector

open Filter MvPolynomial

variable (p : ℕ) [hp : Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

@[inherit_doc] local notation "𝕎" => WittVector p

variable {p}

/-- Evaluating a polynomial of weight at least `p ^ (r + m)`, all of whose variables `v` have
weight at most `p ^ ℓ v`, at a point whose coordinates of nonzero weight lie in `𝔞`, and in `𝔞 ^ m`
when `ℓ v > r`, gives an element of `𝔞 ^ m`. -/
private theorem aeval_mem_pow_of_le {σ : Type*} {w ℓ : σ → ℕ} {φ : MvPolynomial σ ℤ} {D : ℕ}
    (hφ : φ.IsWeightedHomogeneous w D) (hw : ∀ v, w v ≤ p ^ ℓ v) {𝔞 : Ideal R} {x : σ → R}
    (hx : ∀ v, w v ≠ 0 → x v ∈ 𝔞) {r m : ℕ} (hxr : ∀ v, w v ≠ 0 → r < ℓ v → x v ∈ 𝔞 ^ m)
    (hD : p ^ (r + m) ≤ D) : aeval x φ ∈ 𝔞 ^ m := by
  refine hφ.aeval_mem_pow (b := p ^ r) (pow_pos hp.out.pos r) ?_ hx fun v hv ↦
    hxr v (by omega) ((pow_lt_pow_iff_right₀ hp.out.one_lt).1 (hv.trans_le (hw v)))
  calc p ^ r * m ≤ p ^ r * p ^ m := Nat.mul_le_mul_left _ (Nat.lt_pow_self hp.out.one_lt).le
    _ = p ^ (r + m) := (pow_add _ _ _).symm
    _ ≤ D := hD

/-- The coordinates `aeval x (φ n)` of a Witt vector operation tend to zero `𝔞`-adically when the
`φ n` are weighted homogeneous of weight at least `p ^ n`, every variable `v` has weight at most
`p ^ ℓ v`, and the inputs `x v` of nonzero weight lie in `𝔞` and tend to zero `𝔞`-adically as
`ℓ v → ∞`. -/
private theorem eventually_aeval_mem_pow {σ : Type*} {w ℓ : σ → ℕ} {φ : ℕ → MvPolynomial σ ℤ}
    {D : ℕ → ℕ} (hφ : ∀ n, (φ n).IsWeightedHomogeneous w (D n)) (hD : ∀ n, p ^ n ≤ D n)
    (hw : ∀ v, w v ≤ p ^ ℓ v) {𝔞 : Ideal R} {x : σ → R} (hx : ∀ v, w v ≠ 0 → x v ∈ 𝔞)
    (hxm : ∀ m, ∃ r, ∀ v, w v ≠ 0 → r < ℓ v → x v ∈ 𝔞 ^ m) (m : ℕ) :
    ∀ᶠ n in atTop, aeval x (φ n) ∈ 𝔞 ^ m := by
  obtain ⟨r, hr⟩ := hxm m
  exact eventually_atTop.2 ⟨r + m, fun n hn ↦ aeval_mem_pow_of_le (hφ n) hw hx hr
    ((Nat.pow_le_pow_right hp.out.pos hn).trans (hD n))⟩

/-- For two Witt vectors with coordinates in `𝔞` tending to zero `𝔞`-adically, the coordinates of
both tend to zero along the second index of `Fin 2 × ℕ`. -/
private theorem exists_uncurry_mem_pow {𝔞 : Ideal R} {x y : 𝕎 R}
    (hx : ∀ m, ∀ᶠ n in atTop, x.coeff n ∈ 𝔞 ^ m) (hy : ∀ m, ∀ᶠ n in atTop, y.coeff n ∈ 𝔞 ^ m)
    (m : ℕ) : ∃ r, ∀ v : Fin 2 × ℕ, r < v.2 → Function.uncurry ![x.coeff, y.coeff] v ∈ 𝔞 ^ m := by
  obtain ⟨r₁, h₁⟩ := eventually_atTop.1 (hx m)
  obtain ⟨r₂, h₂⟩ := eventually_atTop.1 (hy m)
  refine ⟨max r₁ r₂, fun ⟨i, j⟩ hj ↦ ?_⟩
  fin_cases i
  · exact h₁ j (by simp at hj; omega)
  · exact h₂ j (by simp at hj; omega)

variable (p) in
/-- Zink's ideal `W^(𝔞)` of the Witt vectors whose coordinates lie in `𝔞` and tend to zero for the
`𝔞`-adic topology: for every `m`, all but finitely many coordinates lie in `𝔞 ^ m`. It is an ideal
of `W(R)` because the Witt polynomials are isobaric. -/
def decayingIdeal (𝔞 : Ideal R) : Ideal (𝕎 R) where
  carrier := {x | (∀ n, x.coeff n ∈ 𝔞) ∧ ∀ m, ∀ᶠ n in atTop, x.coeff n ∈ 𝔞 ^ m}
  zero_mem' := ⟨fun n ↦ by simp, fun m ↦ Eventually.of_forall fun n ↦ by simp⟩
  add_mem' {x y} hx hy := by
    refine ⟨mem_ideal_iff.1 (add_mem (mem_ideal_iff.2 hx.1) (mem_ideal_iff.2 hy.1)), fun m ↦ ?_⟩
    simp only [add_coeff, peval]
    refine eventually_aeval_mem_pow (isWeightedHomogeneous_wittAdd p) (fun _ ↦ le_rfl)
      (ℓ := Prod.snd) (fun _ ↦ le_rfl) (fun ⟨i, j⟩ _ ↦ ?_) (fun m ↦ ?_) m
    · fin_cases i
      exacts [hx.1 j, hy.1 j]
    · obtain ⟨r, hr⟩ := exists_uncurry_mem_pow hx.2 hy.2 m
      exact ⟨r, fun v _ ↦ hr v⟩
  smul_mem' c {x} hx := by
    refine ⟨mem_ideal_iff.1 (Ideal.mul_mem_left _ c (mem_ideal_iff.2 hx.1)), fun m ↦ ?_⟩
    simp only [smul_eq_mul, mul_coeff, peval]
    -- Only the coordinates of `x` carry weight; those of `c` have weight zero.
    refine eventually_aeval_mem_pow (isWeightedHomogeneous_wittMul p 0 1)
      (fun _ ↦ by rw [zero_add, one_mul])
      (ℓ := Prod.snd) (fun ⟨i, j⟩ ↦ ?_) (fun ⟨i, j⟩ hij ↦ ?_) (fun m ↦ ?_) m
    · fin_cases i <;> simp
    · fin_cases i
      · simp at hij
      · exact hx.1 j
    · obtain ⟨r, hr⟩ := eventually_atTop.1 (hx.2 m)
      refine ⟨r, fun ⟨i, j⟩ hij hj ↦ ?_⟩
      fin_cases i
      · simp at hij
      · exact hr j hj.le

variable {𝔞 𝔟 : Ideal R} {x : WittVector p R}

/-- A Witt vector lies in `W^(𝔞)` exactly when its coordinates lie in `𝔞` and, for every `m`, all
but finitely many of them lie in `𝔞 ^ m`. -/
theorem mem_decayingIdeal_iff :
    x ∈ decayingIdeal p 𝔞 ↔ (∀ n, x.coeff n ∈ 𝔞) ∧ ∀ m, ∀ᶠ n in atTop, x.coeff n ∈ 𝔞 ^ m :=
  Iff.rfl

/-- `W^(𝔞)` is contained in the Witt ideal `W(𝔞)`. -/
theorem decayingIdeal_le_ideal : decayingIdeal p 𝔞 ≤ ideal p 𝔞 := fun _ hx ↦
  mem_ideal_iff.2 (mem_decayingIdeal_iff.1 hx).1

/-- `W^(𝔞)` is monotone in `𝔞`. -/
theorem decayingIdeal_mono (h : 𝔞 ≤ 𝔟) : decayingIdeal p 𝔞 ≤ decayingIdeal p 𝔟 := fun _ hx ↦
  have hx := mem_decayingIdeal_iff.1 hx
  mem_decayingIdeal_iff.2
    ⟨fun n ↦ h (hx.1 n), fun m ↦ (hx.2 m).mono fun _ hn ↦ Ideal.pow_right_mono h m hn⟩

/-- `W^(0) = 0`. -/
@[simp]
theorem decayingIdeal_bot : decayingIdeal p (⊥ : Ideal R) = ⊥ :=
  eq_bot_iff.2 (decayingIdeal_le_ideal.trans (ideal_bot (p := p)).le)

/-- For the unit ideal every Witt vector qualifies: `W^(⊤)` is all of `W(R)`. -/
@[simp]
theorem decayingIdeal_top : decayingIdeal p (⊤ : Ideal R) = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_decayingIdeal_iff.2 ⟨fun _ ↦ trivial, fun m ↦ by simp [Ideal.top_pow]⟩

/-- The Teichmüller lift `[a]` lies in `W^(𝔞)` exactly when `a ∈ 𝔞`. -/
@[simp]
theorem teichmuller_mem_decayingIdeal_iff {a : R} : teichmuller p a ∈ decayingIdeal p 𝔞 ↔ a ∈ 𝔞 :=
  ⟨fun h ↦ teichmuller_mem_ideal_iff.1 (decayingIdeal_le_ideal h), fun h ↦
    mem_decayingIdeal_iff.2 ⟨mem_ideal_iff.1 (teichmuller_mem_ideal_iff.2 h), fun m ↦
      eventually_atTop.2 ⟨1, fun n hn ↦ by simp [teichmuller_coeff_pos p a n hn]⟩⟩⟩

/-- A Verschiebung `V x` lies in `W^(𝔞)` exactly when `x` does: `V` shifts the coordinates. -/
@[simp]
theorem verschiebung_mem_decayingIdeal_iff :
    verschiebung x ∈ decayingIdeal p 𝔞 ↔ x ∈ decayingIdeal p 𝔞 := by
  simp only [mem_decayingIdeal_iff, ← mem_ideal_iff, verschiebung_mem_ideal_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun m ↦ ?_
  conv_lhs => rw [← map_add_atTop_eq_nat 1, eventually_map]
  simp only [verschiebung_coeff_succ]

/-- `W^(𝔞)` is stable under the Witt vector Frobenius. -/
theorem frobenius_mem_decayingIdeal (hx : x ∈ decayingIdeal p 𝔞) :
    frobenius x ∈ decayingIdeal p 𝔞 := by
  refine mem_decayingIdeal_iff.2
    ⟨mem_ideal_iff.1 (frobenius_mem_ideal (decayingIdeal_le_ideal hx)), fun m ↦ ?_⟩
  replace hx := mem_decayingIdeal_iff.1 hx
  simp only [coeff_frobenius]
  refine eventually_aeval_mem_pow (isWeightedHomogeneous_frobeniusPoly p)
    (fun n ↦ Nat.pow_le_pow_right hp.out.pos n.le_succ) (ℓ := id) (fun _ ↦ le_rfl)
    (fun j _ ↦ hx.1 j) (fun m ↦ ?_) m
  obtain ⟨r, hr⟩ := eventually_atTop.1 (hx.2 m)
  exact ⟨r, fun j _ hj ↦ hr j hj.le⟩

/-- A ring map carrying `𝔞` into `𝔟` carries `W^(𝔞)` into `W^(𝔟)`. -/
theorem map_mem_decayingIdeal (f : R →+* S) {𝔟 : Ideal S} (h : 𝔞 ≤ 𝔟.comap f)
    (hx : x ∈ decayingIdeal p 𝔞) : map f x ∈ decayingIdeal p 𝔟 := by
  replace hx := mem_decayingIdeal_iff.1 hx
  exact mem_decayingIdeal_iff.2 ⟨fun n ↦ h (hx.1 n), fun m ↦ (hx.2 m).mono fun n hn ↦
    (Ideal.pow_right_mono h m).trans (Ideal.le_comap_pow f m) hn⟩

/-- The coefficient map of a ring homomorphism `f` sends `W^(ker f)` to zero. -/
theorem map_eq_zero_of_mem_decayingIdeal (f : R →+* S) (hx : x ∈ decayingIdeal p (RingHom.ker f)) :
    map f x = 0 :=
  RingHom.mem_ker.1 (ker_map (p := p) f ▸ decayingIdeal_le_ideal hx)

/-- For a nilpotent ideal `𝔞`, `W^(𝔞)` consists of the Witt vectors with coordinates in `𝔞` of
which only finitely many are nonzero. -/
theorem mem_decayingIdeal_iff_of_isNilpotent (h𝔞 : IsNilpotent 𝔞) :
    x ∈ decayingIdeal p 𝔞 ↔ (∀ n, x.coeff n ∈ 𝔞) ∧ ∀ᶠ n in atTop, x.coeff n = 0 := by
  obtain ⟨k, hk⟩ := h𝔞
  rw [mem_decayingIdeal_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ (h k).mono fun n hn ↦ ?_, fun h m ↦ ?_⟩
  · rwa [hk, Submodule.zero_eq_bot, Ideal.mem_bot] at hn
  · exact h.mono fun n hn ↦ by simp [hn]

/-- A Witt vector lies in `W^(𝔞)` exactly when, for every `m`, its reduction modulo `𝔞 ^ m` lies in
`W^` of the image of `𝔞` in `R ⧸ 𝔞 ^ m`, a nilpotent ideal. -/
theorem mem_decayingIdeal_iff_forall_map_mk :
    x ∈ decayingIdeal p 𝔞 ↔ ∀ m, map (Ideal.Quotient.mk (𝔞 ^ m)) x ∈
      decayingIdeal p (𝔞.map (Ideal.Quotient.mk (𝔞 ^ m))) := by
  refine ⟨fun hx _ ↦ map_mem_decayingIdeal _ Ideal.le_comap_map hx, fun h ↦ ?_⟩
  refine mem_decayingIdeal_iff.2 ⟨fun n ↦ ?_, fun m ↦ ?_⟩
  · have hn := (mem_decayingIdeal_iff.1 (h 1)).1 n
    rwa [map_coeff, pow_one, Ideal.mem_quotient_iff_mem le_rfl] at hn
  · refine ((mem_decayingIdeal_iff.1 (h m)).2 m).mono fun n hn ↦ ?_
    rwa [map_coeff, ← Ideal.map_pow, Ideal.mem_quotient_iff_mem le_rfl] at hn

end WittVector
