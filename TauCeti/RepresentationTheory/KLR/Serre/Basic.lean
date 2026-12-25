/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Concatenation.Basic
public import TauCeti.RepresentationTheory.KLR.DividedPower.Word
public import TauCeti.RepresentationTheory.KLR.Serre.Crossings
public import TauCeti.RingTheory.Idempotents.SplitComplex

/-!
# The Serre decomposition

Let `i ≠ j` be colours with Cartan entry `a_ij = 1 - m`, so that `m` is the exponent in the Serre
relation between them. In the finite-colour quiver Hecke algebra `R` on `m + 1` strands consider
the idempotents

`E_l = e(i^(l) j i^(m-l))`, `0 ≤ l ≤ m`,

made of a divided-power idempotent on the first `l` strands, a strand of colour `j` and a
divided-power idempotent on the last `m - l` strands. Counting strands and crossings from zero, put

* `d_l = E_l ψ_l ψ_(l-1) ⋯ ψ_0 E_(l+1)` (the differentials),
* `η_l = E_(l+1) ψ_l ψ_(l+1) ⋯ ψ_(m-1) E_l` (the homotopies).

Right multiplication by them gives maps `R E_l ⇄ R E_(l+1)`. With `t = t_ij` the leading unit of
`Q_ij(u, v) = t u^(m-1) + (terms of lower degree in u)`, they satisfy

* `d_l d_(l+1) = 0` and `η_(l+1) η_l = 0`;
* `d_0 η_0 = (-1)^(m-1) t E_0` and `η_(m-1) d_(m-1) = t E_m`;
* `d_(l+1) η_(l+1) - η_l d_l = (-1)^(m-l-2) t E_(l+1)` for `l + 1 < m`.

So the `d_l` form a split complex, contracted by `(-1)^(l+m+1) t⁻¹ η_l`, and the sum of the
differential and the contraction is an isomorphism of left modules

`⨁_(l even) R E_l ≅ ⨁_(l odd) R E_l`

(`TauCeti.KLR.QuiverHeckeAlgebra.serreEquiv`). It is the module-theoretic counterpart of the
divided-power Serre relation `∑ (-1)^l θᵢ^(l) θⱼ θᵢ^(m-l) = 0`. Everything holds over every
commutative ring, for every finite colour set and all parameters; `m = 1` is the case of
disconnected colours.

The two vanishing products hold for all colours and every `m`: they only use the relations of
`TauCeti.KLR.IsSerreCrossings`. For the homotopy identities, the square of a crossing at an end of
the complex is `Q_ij` in two dots, and the failure of the braid relation at the strand `j` inside
the complex is a divided difference of `Q_ij` in three dots. Next to `E_l` the remaining crossings
annihilate every monomial in the dots of too small a degree in the strands of colour `i`, and only
the leading term `t u^(m-1)` survives.

The sequences, idempotents, differentials and homotopies are indexed by all natural numbers `l`,
with `E_l = 0` for `l > m` and `d_l = η_l = 0` for `l ≥ m`.

## Main definitions

* `TauCeti.KLR.QuiverHeckeAlgebra.serreIdempotent`: the idempotents `E_l`; see
  `TauCeti.KLR.QuiverHeckeAlgebra.blockMap_dividedPowerWordIdempotent_eq_serreIdempotent` for the
  comparison with the idempotents of words with divided powers.
* `TauCeti.KLR.QuiverHeckeAlgebra.serreDifferential`,
  `TauCeti.KLR.QuiverHeckeAlgebra.serreHomotopy` and
  `TauCeti.KLR.QuiverHeckeAlgebra.serreNormalizedHomotopy`: the elements `d_l`, `η_l` and
  `(-1)^(l+m+1) t⁻¹ η_l`.
* `TauCeti.KLR.QuiverHeckeAlgebra.serreEquiv`: the Serre decomposition.

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.serreDifferential_mul_serreDifferential` and
  `TauCeti.KLR.QuiverHeckeAlgebra.serreHomotopy_mul_serreHomotopy`: the vanishing products.
* `TauCeti.KLR.QuiverHeckeAlgebra.serreDifferential_zero_mul_serreHomotopy_zero`,
  `TauCeti.KLR.QuiverHeckeAlgebra.serreHomotopy_mul_serreDifferential_last` and
  `TauCeti.KLR.QuiverHeckeAlgebra.serreDifferential_mul_serreHomotopy_sub`: the homotopy identities.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Proposition 2.13 (simply laced).
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups II*,
  Proposition 6.
* R. Rouquier, *2-Kac–Moody algebras*, Lemma 3.13.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k)

/-! ### Generators indexed by natural numbers -/

/-- The crossing `ψ_s` on `m + 1` strands, for a natural number `s`; it is zero unless `s < m`. -/
def crossingAt (m s : ℕ) : QuiverHeckeAlgebra P (m + 1) := if h : s < m then psi ⟨s, h⟩ else 0

@[simp]
theorem crossingAt_of_lt {m s : ℕ} (h : s < m) : crossingAt P m s = psi ⟨s, h⟩ :=
  dite_eq_left h

/-- A crossing at an out-of-range index is zero. -/
@[simp]
theorem crossingAt_of_le {m s : ℕ} (h : m ≤ s) : crossingAt P m s = 0 :=
  dite_eq_right (not_lt.mpr h)

/-- The sequence `i ⋯ i j i ⋯ i` of `m + 1` colours with `j` in position `l`, counted from zero. -/
def serreSequence (m : ℕ) (i j : I) (l : ℕ) : Fin (m + 1) → I := fun r => if r.val = l then j else i

omit [Fintype I] [DecidableEq I] in
@[simp]
theorem serreSequence_apply (m : ℕ) (i j : I) (l : ℕ) (r : Fin (m + 1)) :
    serreSequence m i j l r = if r.val = l then j else i := (rfl)

/-- The Serre idempotent `E_l = e(i^(l) j i^(m-l))` on `m + 1` strands. It is zero for `l > m`. -/
def serreIdempotent (m : ℕ) (i j : I) (l : ℕ) : QuiverHeckeAlgebra P (m + 1) :=
  if h : l ≤ m then
    blockMap P 0 l (m + 1) (by omega) (dividedPowerIdempotent P l i) *
      blockMap P (l + 1) (m - l) (m + 1) (by omega) (dividedPowerIdempotent P (m - l) i) *
        e (serreSequence m i j l)
  else 0

section

variable {m : ℕ} (i j : I)

theorem serreIdempotent_of_le {l : ℕ} (h : l ≤ m) :
    serreIdempotent P m i j l =
      blockMap P 0 l (m + 1) (by omega) (dividedPowerIdempotent P l i) *
        blockMap P (l + 1) (m - l) (m + 1) (by omega) (dividedPowerIdempotent P (m - l) i) *
          e (serreSequence m i j l) :=
  dite_eq_left h

@[simp]
theorem serreIdempotent_of_lt {l : ℕ} (h : m < l) : serreIdempotent P m i j l = 0 :=
  dite_eq_right (by omega)

/-! ### The crossing relations -/

variable {P}

omit [Fintype I] [DecidableEq I] in
private theorem serreSequence_comp_swap {s : ℕ} (hs : s < m) :
    serreSequence m i j s ∘ Equiv.swap ⟨s, by omega⟩ ⟨s + 1, by omega⟩ =
      serreSequence m i j (s + 1) := by
  funext r
  rcases eq_or_ne r ⟨s, by omega⟩ with rfl | h₀
  · simp
  rcases eq_or_ne r ⟨s + 1, by omega⟩ with rfl | h₁
  · simp
  · have h₀' : r.val ≠ s := fun h => h₀ (Fin.ext h)
    have h₁' : r.val ≠ s + 1 := fun h => h₁ (Fin.ext h)
    simp [Equiv.swap_apply_of_ne_of_ne h₀ h₁, h₀', h₁']

/-- A block of colour `i` in the complement of position `l` is absorbed on the right by every
element supported on the sequence with `j` in position `l` and killed by the crossings of the
block. -/
private theorem mul_block_eq_self {a n l : ℕ} (hn : a + n ≤ m + 1) (hl : l < a ∨ a + n ≤ l)
    {x : QuiverHeckeAlgebra P (m + 1)} (hx : x * e (serreSequence m i j l) = x)
    (hψ : ∀ r : Fin (n - 1), x * psi ⟨a + r, by omega⟩ = 0) :
    x * blockMap P a n (m + 1) hn (dividedPowerIdempotent P n i) = x := by
  refine (mul_map_dividedPowerIdempotent_eq_self_iff P n i _).mpr
    ⟨?_, fun r => by rw [blockMap_psi, hψ]⟩
  have hc : (fun r : Fin n => serreSequence m i j l ⟨a + r, by omega⟩) = fun _ => i :=
    funext fun r => by simp; omega
  rw [← hx, mul_assoc, e_mul_blockMap_e, ite_eq_left hc]

/-- The three commuting idempotents whose product is the Serre idempotent. -/
private theorem serreIdempotent_blocks {l : ℕ} (h : l ≤ m) {B B' : QuiverHeckeAlgebra P (m + 1)}
    (hB : blockMap P 0 l (m + 1) (by omega) (dividedPowerIdempotent P l i) = B)
    (hB' : blockMap P (l + 1) (m - l) (m + 1) (by omega)
      (dividedPowerIdempotent P (m - l) i) = B') :
    serreIdempotent P m i j l = B * B' * e (serreSequence m i j l) ∧
      IsIdempotentElem B ∧ IsIdempotentElem B' ∧ Commute B B' ∧
      Commute B (e (serreSequence m i j l)) ∧ Commute B' (e (serreSequence m i j l)) := by
  subst hB hB'
  exact ⟨serreIdempotent_of_le P i j h,
    (isIdempotentElem_dividedPowerIdempotent P l i).map _,
    (isIdempotentElem_dividedPowerIdempotent P (m - l) i).map _,
    commute_blockMap _ _ (by omega) _ _,
    commute_blockMap_e_of_const (c := i) (fun r => by simp; omega) _,
    commute_blockMap_e_of_const (c := i) (fun r => by simp; omega) _⟩

/-- The sequence idempotents of the three blocks multiply to that of the whole sequence. -/
private theorem blockMap_e_mul_serreSequence {l : ℕ} (hl : l ≤ m) :
    blockMap P 0 l (m + 1) (by omega) (e fun _ => i) *
      (blockMap P l 1 (m + 1) (by omega) (e fun _ => j) *
        blockMap P (l + 1) (m - l) (m + 1) (by omega) (e fun _ => i)) =
      e (serreSequence m i j l) := by
  refine eq_of_forall_mul_e_eq fun s => ?_
  rw [mul_assoc, mul_assoc, blockMap_e_mul_e, e_mul_e]
  rcases eq_or_ne (serreSequence m i j l) s with rfl | hs
  · have h₁ : (fun r : Fin l => serreSequence m i j l ⟨0 + r, by omega⟩) = fun _ => i :=
      funext fun r => by simp; omega
    have h₂ : (fun r : Fin 1 => serreSequence m i j l ⟨l + r, by omega⟩) = fun _ => j :=
      funext fun r => by simp
    have h₃ : (fun r : Fin (m - l) => serreSequence m i j l ⟨l + 1 + r, by omega⟩) =
        fun _ => i := funext fun r => by simp; omega
    rw [ite_eq_left h₃, blockMap_e_mul_e, ite_eq_left h₂, blockMap_e_mul_e, ite_eq_left h₁,
      ite_eq_left rfl]
  · rw [ite_eq_right hs]
    split_ifs with h₃
    · rw [blockMap_e_mul_e]
      split_ifs with h₂
      · rw [blockMap_e_mul_e, ite_eq_right fun h₁ => hs (funext fun r => ?_)]
        rw [serreSequence_apply]
        rcases lt_trichotomy r.val l with hr | hr | hr
        · simpa [hr.ne] using (congrFun h₁ ⟨r, hr⟩).symm
        · simpa [← hr] using (congrFun h₂ 0).symm
        · simpa [hr.ne', show l + 1 + (r.val - (l + 1)) = r by omega] using
            (congrFun h₃ ⟨r - (l + 1), by omega⟩).symm
      · rw [mul_zero]
    · rw [mul_zero, mul_zero]

variable (P) in
/-- The Serre idempotent `E_l` is the divided-power idempotent of the word `i^(l) j i^(m-l)`, read
on `m + 1` strands. -/
theorem blockMap_dividedPowerWordIdempotent_eq_serreIdempotent {l : ℕ} (hl : l ≤ m)
    (h : 0 + dividedPowerWordLength [(i, l), (j, 1), (i, m - l)] ≤ m + 1) :
    blockMap P 0 _ (m + 1) h (dividedPowerWordIdempotent P [(i, l), (j, 1), (i, m - l)]) =
      serreIdempotent P m i j l := by
  obtain ⟨-, -, -, -, -, hε'⟩ := serreIdempotent_blocks (P := P) i j hl rfl rfl
  simp only [blockMap_dividedPowerWordIdempotent_cons, dividedPowerWordIdempotent_nil, map_one,
    mul_one, Nat.zero_add, dividedPowerIdempotent_of_le_one P 1 j le_rfl]
  have hB : blockMap P 0 l (m + 1) (by omega) (dividedPowerIdempotent P l i) *
      blockMap P 0 l (m + 1) (by omega) (e fun _ => i) =
      blockMap P 0 l (m + 1) (by omega) (dividedPowerIdempotent P l i) := by
    rw [← map_mul, dividedPowerIdempotent_mul_e]
  have hB' : blockMap P (l + 1) (m - l) (m + 1) (by omega) (e fun _ => i) *
      blockMap P (l + 1) (m - l) (m + 1) (by omega) (dividedPowerIdempotent P (m - l) i) =
      blockMap P (l + 1) (m - l) (m + 1) (by omega) (dividedPowerIdempotent P (m - l) i) := by
    rw [← map_mul, e_mul_dividedPowerIdempotent]
  rw [serreIdempotent_of_le P i j hl, mul_assoc, hε'.eq,
    ← blockMap_e_mul_serreSequence (P := P) i j hl, mul_assoc, mul_assoc, hB',
    ← mul_assoc _ (blockMap P 0 l _ _ _), hB]

/-- The Serre idempotents are idempotent. -/
theorem isIdempotentElem_serreIdempotent (l : ℕ) :
    IsIdempotentElem (serreIdempotent P m i j l) := by
  rcases le_or_gt l m with h | h
  · obtain ⟨hE, hB, hB', hc, hε, hε'⟩ := serreIdempotent_blocks (P := P) i j h rfl rfl
    rw [hE]
    exact (hB.mul_of_commute hc hB').mul_of_commute (hε.mul_left hε')
      (isIdempotentElem_e P (m + 1) _)
  · rw [serreIdempotent_of_lt P i j h]
    exact IsIdempotentElem.zero

/-- The Serre idempotent lies under its sequence idempotent on the left. -/
@[simp]
theorem e_mul_serreIdempotent (l : ℕ) :
    e (serreSequence m i j l) * serreIdempotent P m i j l = serreIdempotent P m i j l := by
  rcases le_or_gt l m with h | h
  · obtain ⟨hE, -, -, -, hε, hε'⟩ := serreIdempotent_blocks (P := P) i j h rfl rfl
    rw [hE, ← mul_assoc, ← (hε.mul_left hε').eq, mul_assoc, (isIdempotentElem_e P _ _).eq]
  · rw [serreIdempotent_of_lt P i j h, mul_zero]

/-- The Serre idempotent lies under its sequence idempotent on the right. -/
@[simp]
theorem serreIdempotent_mul_e (l : ℕ) :
    serreIdempotent P m i j l * e (serreSequence m i j l) = serreIdempotent P m i j l := by
  rcases le_or_gt l m with h | h
  · rw [serreIdempotent_of_le P i j h, mul_assoc, (isIdempotentElem_e P _ _).eq]
  · rw [serreIdempotent_of_lt P i j h, zero_mul]

private theorem exists_serreIdempotent_eq_mul_crossingAt {l s : ℕ} (hl : l ≤ m) (hs : s < m)
    (h₀ : s ≠ l) (h₁ : s + 1 ≠ l) : ∃ w, serreIdempotent P m i j l = w * crossingAt P m s := by
  obtain ⟨hE, -, -, hc, hε, hε'⟩ := serreIdempotent_blocks (P := P) i j hl rfl rfl
  rcases Nat.lt_or_ge s l with h | h
  · obtain ⟨w, hw⟩ := exists_dividedPowerIdempotent_eq_mul_psi P l i ⟨s, by omega⟩
    refine ⟨blockMap P (l + 1) (m - l) (m + 1) (by omega) (dividedPowerIdempotent P (m - l) i) *
      e (serreSequence m i j l) * blockMap P 0 l (m + 1) (by omega) w, ?_⟩
    rw [hE, mul_assoc, (hc.mul_right hε).eq, hw]
    simp [crossingAt_of_lt P hs, mul_assoc]
  · obtain ⟨w, hw⟩ := exists_dividedPowerIdempotent_eq_mul_psi P (m - l) i ⟨s - (l + 1), by omega⟩
    refine ⟨blockMap P 0 l (m + 1) (by omega) (dividedPowerIdempotent P l i) *
      e (serreSequence m i j l) * blockMap P (l + 1) (m - l) (m + 1) (by omega) w, ?_⟩
    rw [hE, mul_assoc, hε'.eq, hw]
    simp [crossingAt_of_lt P hs, mul_assoc, show l + 1 + (s - (l + 1)) = s by omega]

/-- A crossing away from the distinguished strand annihilates the Serre idempotent on the right. -/
theorem serreIdempotent_mul_crossingAt {l s : ℕ} (hl : l ≤ m) (hs : s < m)
    (h₀ : s ≠ l) (h₁ : s + 1 ≠ l) : serreIdempotent P m i j l * crossingAt P m s = 0 := by
  obtain ⟨w, hw⟩ := exists_serreIdempotent_eq_mul_crossingAt (P := P) i j hl hs h₀ h₁
  have hc := commute_psi_e_of_eq (P := P) (n := m + 1) ⟨s, hs⟩
    (i := serreSequence m i j l) (by simp [h₀, h₁])
  calc
    _ = serreIdempotent P m i j l * e (serreSequence m i j l) * crossingAt P m s := by
      rw [serreIdempotent_mul_e]
    _ = w * (psi ⟨s, hs⟩ * psi ⟨s, hs⟩ * e (serreSequence m i j l)) := by
      rw [mul_assoc, crossingAt_of_lt P hs, ← hc.eq, ← mul_assoc, hw, crossingAt_of_lt P hs]
      simp only [mul_assoc]
    _ = 0 := by rw [psi_mul_self_mul_e_of_eq _ (by simp [h₀, h₁]), mul_zero]

/-- Right absorption by the Serre idempotent is equivalent to sequence support and annihilation
by all crossings away from the distinguished strand. -/
theorem mul_serreIdempotent_eq_self_iff {l : ℕ} (hl : l ≤ m)
    {x : QuiverHeckeAlgebra P (m + 1)} :
    x * serreIdempotent P m i j l = x ↔
      x * e (serreSequence m i j l) = x ∧
        ∀ s < m, s ≠ l → s + 1 ≠ l → x * crossingAt P m s = 0 := by
  refine ⟨fun h => ⟨?_, fun s hs h₀ h₁ => ?_⟩, fun ⟨hx, hψ⟩ => ?_⟩
  · rw [← h, mul_assoc, serreIdempotent_mul_e]
  · rw [← h, mul_assoc, serreIdempotent_mul_crossingAt i j hl hs h₀ h₁, mul_zero]
  · have hψ' {s : ℕ} (hs : s < m) (h₀ : s ≠ l) (h₁ : s + 1 ≠ l) : x * psi ⟨s, hs⟩ = 0 := by
      rw [← crossingAt_of_lt P hs, hψ s hs h₀ h₁]
    rw [serreIdempotent_of_le P i j hl, ← mul_assoc, ← mul_assoc,
      mul_block_eq_self i j (by omega) (by omega) hx
        (fun r => hψ' (s := 0 + r) (by omega) (by omega) (by omega)),
      mul_block_eq_self i j (by omega) (by omega) hx
        (fun r => hψ' (s := l + 1 + r) (by omega) (by omega) (by omega)), hx]

variable (P) in
/-- The crossings, sequence idempotents and Serre idempotents satisfy the relations from which the
Serre complex is built. -/
theorem isSerreCrossings : IsSerreCrossings m (crossingAt P m)
    (fun l => e (serreSequence m i j l)) (serreIdempotent P m i j) where
  distant {r s} hr hs := by
    rw [crossingAt_of_lt P hs, crossingAt_of_lt P (by omega)]
    exact commute_psi (.inl hr)
  commute {l s} _ hs h₀ h₁ := by
    rw [crossingAt_of_lt P hs]
    exact commute_psi_e_of_eq _ (by simp [h₀, h₁])
  square {l s} _ hs h₀ h₁ := by
    rw [crossingAt_of_lt P hs]
    exact psi_mul_self_mul_e_of_eq _ (by simp [h₀, h₁])
  braid {l r} _ hr hl := by
    rw [crossingAt_of_lt P hr, crossingAt_of_lt P (by omega), ← sub_eq_zero, ← sub_mul,
      psi_braid (r := ⟨r, by omega⟩) (s := ⟨r + 1, hr⟩) rfl]
    split_ifs with h
    · have hij : serreSequence m i j l ⟨r, by omega⟩ = serreSequence m i j l ⟨r + 1, by omega⟩ := by
        by_cases h₀ : r = l
        · have : j = i := by simpa [h₀, show l + 1 + 1 ≠ l by omega] using h
          simp [this]
        · simp [h₀, Ne.symm hl]
      rw [hij, P.braidPolynomial_self, map_zero, zero_mul]
    · rfl
  shift {s} hs := by
    rw [crossingAt_of_lt P hs, e_mul_psi, serreSequence_comp_swap i j hs]
  shift' {s} hs := by
    rw [crossingAt_of_lt P hs, psi_mul_e, serreSequence_comp_swap i j hs]
  idem {l} := (isIdempotentElem_serreIdempotent i j l).eq
  left {l} := e_mul_serreIdempotent i j l
  factor hl hs h₀ h₁ := exists_serreIdempotent_eq_mul_crossingAt (P := P) i j hl hs h₀ h₁
  absorb hl := mul_serreIdempotent_eq_self_iff i j hl

variable (P) in
/-- On three strands the middle Serre idempotent is the sequence idempotent `e(iji)`. -/
theorem serreIdempotent_two_one : serreIdempotent P 2 i j 1 = e ![i, j, i] := by
  have hs : serreSequence 2 i j 1 = ![i, j, i] := by
    funext r
    fin_cases r <;> rfl
  rw [serreIdempotent_of_le P i j (by omega), dividedPowerIdempotent_of_le_one P 1 i le_rfl,
    hs, mul_assoc, blockMap_e_mul_e,
    ite_eq_left (funext fun r => by fin_cases r; rfl), blockMap_e_mul_e,
    ite_eq_left (funext fun r => by fin_cases r; rfl)]

/-! ### Dots on the Serre idempotents -/

variable (P m) in
/-- The dot `y_r` on `m + 1` strands, for a natural number `r`. -/
private def dotAt (r : ℕ) : QuiverHeckeAlgebra P (m + 1) := if h : r < m + 1 then y ⟨r, h⟩ else 0

variable (P m) in
/-- The equal-colour idempotent of the crossing `ψ_s`, for a natural number `s`. -/
private def sameColorAt (s : ℕ) : QuiverHeckeAlgebra P (m + 1) :=
  if h : s < m then sameColorIdempotent P ⟨s, h⟩ else 0

private theorem dotAt_of_lt {r : ℕ} (h : r < m + 1) : dotAt P m r = y ⟨r, h⟩ := dite_eq_left h

private theorem commute_dotAt (r s : ℕ) : Commute (dotAt P m r) (dotAt P m s) := by
  rw [dotAt, dotAt]
  split_ifs <;> simp [commute_y]

private theorem commute_dotAt_sameColorAt (r s : ℕ) :
    Commute (dotAt P m r) (sameColorAt P m s) := by
  rw [dotAt, sameColorAt]
  split_ifs
  · rw [sameColorIdempotent_eq_diagonal]
    exact (commute_diagonal_y _ _).symm
  all_goals simp

private theorem commute_dotAt_crossingAt (r s : ℕ) (hs : s < m) (h₀ : r ≠ s) (h₁ : r ≠ s + 1) :
    Commute (dotAt P m r) (crossingAt P m s) := by
  rw [dotAt, crossingAt_of_lt P hs]
  split_ifs
  · exact (commute_psi_y _ _ h₀ h₁).symm
  · exact Commute.zero_left _

private theorem commute_dotAt_e (r : ℕ) (l : Fin (m + 1) → I) :
    Commute (dotAt P m r) (e l) := by
  rw [dotAt]
  split_ifs
  · exact commute_y_e _ _
  · exact Commute.zero_left _

private theorem dotAt_succ_mul_crossingAt (s : ℕ) (hs : s < m) :
    dotAt P m (s + 1) * crossingAt P m s =
      crossingAt P m s * dotAt P m s + sameColorAt P m s := by
  rw [dotAt_of_lt (by omega), dotAt_of_lt (by omega), crossingAt_of_lt P hs, sameColorAt,
    dite_eq_left hs]
  exact y_succ_mul_psi (P := P) (n := m + 1) ⟨s, hs⟩

private theorem dotAt_mul_crossingAt (s : ℕ) (hs : s < m) :
    dotAt P m s * crossingAt P m s =
      crossingAt P m s * dotAt P m (s + 1) - sameColorAt P m s := by
  rw [dotAt_of_lt (by omega), dotAt_of_lt (by omega), crossingAt_of_lt P hs, sameColorAt,
    dite_eq_left hs]
  exact y_mul_psi_eq_sub (P := P) (n := m + 1) ⟨s, hs⟩

private theorem serreIdempotent_mul_sameColorAt {l s : ℕ} (hs : s < m) (h₀ : s ≠ l)
    (h₁ : s + 1 ≠ l) :
    serreIdempotent P m i j l * sameColorAt P m s = serreIdempotent P m i j l := by
  have hc : Commute (sameColorIdempotent P (n := m + 1) ⟨s, hs⟩) (e (serreSequence m i j l)) := by
    rw [sameColorIdempotent_eq_diagonal]
    exact commute_diagonal_e _ _
  rw [sameColorAt, dite_eq_left hs, ← serreIdempotent_mul_e, mul_assoc, ← hc.eq,
    sameColorIdempotent_mul_e, ite_eq_left (by simp [h₀, h₁])]

private theorem serreIdempotent_mul_dotAt_descendingProd {l a : ℕ} (hl : l ≤ m) (ha : a ≤ l - 1) :
    serreIdempotent P m i j l * dotAt P m (l - 1) ^ a * descendingProd (crossingAt P m) (l - 1) =
      if a = l - 1 then serreIdempotent P m i j l else 0 := by
  simpa using mul_pow_mul_descendingProd (σ := 1) (N := l - 1) Commute.one_left commute_dotAt
    commute_dotAt_sameColorAt
    (fun r s hs hr => commute_dotAt_crossingAt r s (by omega) (by omega) (by omega))
    (fun s hs => by rw [dotAt_succ_mul_crossingAt s (by omega), one_mul])
    (fun s hs => serreIdempotent_mul_crossingAt i j hl (by omega) (by omega) (by omega))
    (fun s hs => serreIdempotent_mul_sameColorAt i j (by omega) (by omega) (by omega)) le_rfl ha

private theorem serreIdempotent_mul_dotAt_ascendingProd {l a : ℕ} (hl : l + 1 ≤ m)
    (ha : a ≤ m - (l + 1)) :
    serreIdempotent P m i j l * dotAt P m (l + 1) ^ a * ascendingProd (crossingAt P m) m (l + 1) =
      if a = m - (l + 1) then (-1) ^ (m - (l + 1)) * serreIdempotent P m i j l else 0 :=
  mul_pow_mul_ascendingProd hl commute_dotAt commute_dotAt_sameColorAt
    (fun r s hs hr => commute_dotAt_crossingAt r s hs (by omega) (by omega))
    dotAt_mul_crossingAt
    (fun s hs hr => serreIdempotent_mul_crossingAt i j (by omega) hs (by omega) (by omega))
    (fun s hs hr => serreIdempotent_mul_sameColorAt i j hs (by omega) (by omega)) ha

/-! ### The leading term of the parameter polynomials -/

omit [Fintype I] [DecidableEq I] in
/-- A linear map on two-variable polynomials which sees only the exponent `m - 1` of the first
variable, among exponents at most `m - 1`, picks out the leading unit of `Q_ij`. -/
private theorem map_Q_eq_smul {M : Type*} [AddCommGroup M] [Module k M]
    (Φ : MvPolynomial (Fin 2) k →ₗ[k] M) (z : ℕ → M) (hij : i ≠ j) (hm : 0 < m)
    (ha : A.cartan i j = 1 - m)
    (hΦ : ∀ a b, a ≤ m - 1 → Φ (X 0 ^ a * X 1 ^ b) = if a = m - 1 then z b else 0) :
    Φ (P.Q i j) = (P.t i j hij : k) • z 0 := by
  have hdeg := edgeDegree_eq_sub_one_of_cartan_eq_one_sub A ha
  rcases Nat.eq_or_lt_of_le (show 1 ≤ m from hm) with rfl | hm₁
  · have h := hΦ 0 0 le_rfl
    rw [P.Q_of_cartan_eq_zero hij (by simpa using ha), ← mul_one (C _), ← smul_eq_C_mul, map_smul]
    simpa using congrArg ((P.t i j hij : k) • ·) h
  · have hX (a : ℕ) (ha : a ≤ m - 1) : Φ (X 0 ^ a) = if a = m - 1 then z 0 else 0 := by
      simpa using hΦ a 0 ha
    have hY (b : ℕ) : Φ (X 1 ^ b) = 0 := by
      simpa [show 0 ≠ m - 1 by omega] using hΦ 0 b (Nat.zero_le _)
    rw [P.Q_of_cartan_ne_zero hij (by omega)]
    simp only [← smul_eq_C_mul, smul_mul_assoc, map_add, map_sum, map_smul, hdeg, hX _ le_rfl, hY,
      ite_true, smul_zero, add_zero, add_eq_left]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    have := p.isLt
    rw [hΦ _ _ (by omega), ite_eq_right (by omega), smul_zero]

omit [Fintype I] [DecidableEq I] in
/-- A linear map on three-variable polynomials which sees only the monomials `X₁ ^ c * X₀ ^ b`
with `b + c = m - 2`, among those with `b + c ≤ m - 2`, picks out the leading unit of the braid
polynomial. -/
private theorem map_braidPolynomial_eq_smul {M : Type*} [AddCommGroup M] [Module k M]
    (Φ : MvPolynomial (Fin 3) k →ₗ[k] M) (z : ℕ → M) (hij : i ≠ j) {l : ℕ} (hl : l + 2 ≤ m)
    (ha : A.cartan i j = 1 - m)
    (hΦ : ∀ q c b, b + c + 2 ≤ m →
      Φ (X 2 ^ q * (X 1 ^ c * X 0 ^ b)) = if b = l ∧ c = m - (l + 2) then z q else 0) :
    Φ (P.braidPolynomial i j) = (P.t i j hij : k) • z 0 := by
  have hdeg := edgeDegree_eq_sub_one_of_cartan_eq_one_sub A ha
  rw [P.braidPolynomial_of_cartan_ne_zero hij (by omega)]
  simp only [← smul_eq_C_mul, smul_mul_assoc, map_add, map_sum, map_smul, hdeg, Finset.mul_sum]
  refine (congrArg₂ (· + ·) ?_ (Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ =>
    Finset.sum_eq_zero fun c hc => ?_)).trans (add_zero _)
  · rw [← Finset.smul_sum]
    congr 1
    rw [Finset.sum_eq_single_of_mem (m - (l + 2)) (Finset.mem_range.mpr (by omega))]
    · simpa [show m - 1 - 1 - (m - (l + 2)) = l by omega] using
        hΦ 0 (m - (l + 2)) l (by omega)
    · intro c hc hcl
      have hc := Finset.mem_range.mp hc
      simpa [hcl] using hΦ 0 c (m - 1 - 1 - c) (by omega)
  · have := p.isLt
    have hc := Finset.mem_range.mp hc
    rw [hΦ _ _ _ (by omega), ite_eq_right (by omega), smul_zero]

/-! ### Differentials and homotopies -/

variable (P m) in
/-- The Serre differential `d_l = E_l ψ_l ψ_(l-1) ⋯ ψ_0 E_(l+1)`, with strands and crossings
counted from zero. Right multiplication by `d_l` maps the left ideal generated by `E_l` to the
one generated by `E_(l+1)`. It vanishes for `l ≥ m`. -/
def serreDifferential (l : ℕ) : QuiverHeckeAlgebra P (m + 1) :=
  serreIdempotent P m i j l * descendingProd (crossingAt P m) (l + 1) *
    serreIdempotent P m i j (l + 1)

variable (P m) in
/-- The Serre homotopy `η_l = E_(l+1) ψ_l ψ_(l+1) ⋯ ψ_(m-1) E_l`, with strands and crossings
counted from zero. Right multiplication by `η_l` maps the left ideal generated by `E_(l+1)` to
the one generated by `E_l`. It vanishes for `l ≥ m`. -/
def serreHomotopy (l : ℕ) : QuiverHeckeAlgebra P (m + 1) :=
  serreIdempotent P m i j (l + 1) * ascendingProd (crossingAt P m) m l * serreIdempotent P m i j l

theorem serreDifferential_def (l : ℕ) : serreDifferential P m i j l =
    serreIdempotent P m i j l * descendingProd (crossingAt P m) (l + 1) *
      serreIdempotent P m i j (l + 1) := (rfl)

theorem serreHomotopy_def (l : ℕ) : serreHomotopy P m i j l =
    serreIdempotent P m i j (l + 1) * ascendingProd (crossingAt P m) m l *
      serreIdempotent P m i j l := (rfl)

@[simp]
theorem serreDifferential_of_le {l : ℕ} (h : m ≤ l) : serreDifferential P m i j l = 0 := by
  rw [serreDifferential, serreIdempotent_of_lt P i j (Nat.lt_succ_of_le h), mul_zero]

@[simp]
theorem serreHomotopy_of_le {l : ℕ} (h : m ≤ l) : serreHomotopy P m i j l = 0 := by
  rw [serreHomotopy, serreIdempotent_of_lt P i j (Nat.lt_succ_of_le h), zero_mul, zero_mul]

@[simp]
theorem serreIdempotent_mul_serreDifferential (l : ℕ) :
    serreIdempotent P m i j l * serreDifferential P m i j l = serreDifferential P m i j l := by
  simp only [serreDifferential, ← mul_assoc, (isIdempotentElem_serreIdempotent i j l).eq]

@[simp]
theorem serreDifferential_mul_serreIdempotent (l : ℕ) :
    serreDifferential P m i j l * serreIdempotent P m i j (l + 1) =
      serreDifferential P m i j l := by
  simp only [serreDifferential, mul_assoc, (isIdempotentElem_serreIdempotent i j (l + 1)).eq]

@[simp]
theorem serreIdempotent_mul_serreHomotopy (l : ℕ) :
    serreIdempotent P m i j (l + 1) * serreHomotopy P m i j l = serreHomotopy P m i j l := by
  simp only [serreHomotopy, ← mul_assoc, (isIdempotentElem_serreIdempotent i j (l + 1)).eq]

@[simp]
theorem serreHomotopy_mul_serreIdempotent (l : ℕ) :
    serreHomotopy P m i j l * serreIdempotent P m i j l = serreHomotopy P m i j l := by
  simp only [serreHomotopy, mul_assoc, (isIdempotentElem_serreIdempotent i j l).eq]

/-- The right-hand idempotent of a Serre differential is redundant. -/
theorem serreDifferential_eq_mul_descendingProd {l : ℕ} (h : l < m) : serreDifferential P m i j l =
    serreIdempotent P m i j l * descendingProd (crossingAt P m) (l + 1) :=
  (isSerreCrossings P i j).mul_descendingProd_mul h

/-- The right-hand idempotent of a Serre homotopy is redundant. -/
theorem serreHomotopy_eq_mul_ascendingProd {l : ℕ} (h : l < m) : serreHomotopy P m i j l =
    serreIdempotent P m i j (l + 1) * ascendingProd (crossingAt P m) m l :=
  (isSerreCrossings P i j).mul_ascendingProd_mul h

/-- The Serre differentials form a complex: `d_l d_(l+1) = 0`. -/
@[simp]
theorem serreDifferential_mul_serreDifferential (l : ℕ) :
    serreDifferential P m i j l * serreDifferential P m i j (l + 1) = 0 := by
  rcases Nat.lt_or_ge (l + 1) m with h | h
  · rw [serreDifferential_def i j (l + 1), ← mul_assoc, ← mul_assoc,
      serreDifferential_mul_serreIdempotent, serreDifferential_eq_mul_descendingProd i j (by omega),
      mul_assoc]
    exact (isSerreCrossings P i j).mul_descendingProd_mul_descendingProd h
  · rw [serreDifferential_of_le i j h, mul_zero]

/-- The Serre homotopies compose to zero: `η_(l+1) η_l = 0`. -/
@[simp]
theorem serreHomotopy_mul_serreHomotopy (l : ℕ) :
    serreHomotopy P m i j (l + 1) * serreHomotopy P m i j l = 0 := by
  rcases Nat.lt_or_ge (l + 1) m with h | h
  · rw [serreHomotopy_def i j l, ← mul_assoc, ← mul_assoc,
      serreHomotopy_mul_serreIdempotent, serreHomotopy_eq_mul_ascendingProd i j h, mul_assoc]
    exact (isSerreCrossings P i j).mul_ascendingProd_mul_ascendingProd h
  · rw [serreHomotopy_of_le i j h, zero_mul]

private theorem serreDifferential_mul_serreHomotopy_eq {l : ℕ} (h : l < m) :
    serreDifferential P m i j l * serreHomotopy P m i j l =
      serreIdempotent P m i j l * descendingProd (crossingAt P m) (l + 1) *
        ascendingProd (crossingAt P m) m l * serreIdempotent P m i j l := by
  rw [serreHomotopy, ← mul_assoc, ← mul_assoc, serreDifferential_mul_serreIdempotent,
    serreDifferential_eq_mul_descendingProd i j h]

private theorem serreHomotopy_mul_serreDifferential_eq {l : ℕ} (h : l < m) :
    serreHomotopy P m i j l * serreDifferential P m i j l =
      serreIdempotent P m i j (l + 1) * ascendingProd (crossingAt P m) m l *
        descendingProd (crossingAt P m) (l + 1) * serreIdempotent P m i j (l + 1) := by
  rw [serreDifferential, ← mul_assoc, ← mul_assoc, serreHomotopy_mul_serreIdempotent,
    serreHomotopy_eq_mul_ascendingProd i j h]

/-! ### The homotopy identities -/

section Homotopy

private theorem smul_neg_one_pow_mul (c : k) (n : ℕ) (x : QuiverHeckeAlgebra P (m + 1)) :
    c • ((-1) ^ n * x) = ((-1) ^ n * c) • x := by
  rcases Nat.even_or_odd n with h | h <;> simp [h.neg_one_pow]

/-- Sandwiching the ordered evaluation of a polynomial between two elements, as a linear map. -/
private def evalBetween {N : ℕ} (x z : QuiverHeckeAlgebra P (m + 1))
    (v : Fin N → QuiverHeckeAlgebra P (m + 1)) :
    MvPolynomial (Fin N) k →ₗ[k] QuiverHeckeAlgebra P (m + 1) :=
  LinearMap.mulRight k z ∘ₗ LinearMap.mulLeft k x ∘ₗ orderedProdEval v

private theorem evalBetween_apply {N : ℕ} (x z : QuiverHeckeAlgebra P (m + 1))
    (v : Fin N → QuiverHeckeAlgebra P (m + 1)) (p : MvPolynomial (Fin N) k) :
    evalBetween x z v p = x * orderedProdEval v p * z := (rfl)

/-- A polynomial in the dots next to a Serre idempotent absorbs its sequence idempotent. -/
private theorem serreIdempotent_mul_orderedProdEval_mul_e {N : ℕ} (l : ℕ) (σ : Fin N → ℕ)
    (p : MvPolynomial (Fin N) k) :
    serreIdempotent P m i j l *
        (orderedProdEval (fun t => dotAt P m (σ t)) p * e (serreSequence m i j l)) =
      serreIdempotent P m i j l * orderedProdEval (fun t => dotAt P m (σ t)) p := by
  rw [← (commute_orderedProdEval (fun t => (commute_dotAt_e (σ t) _).symm) p).eq, ← mul_assoc,
    serreIdempotent_mul_e]

variable {i j}

/-- In the endpoint computations only the leading power of the dot on the repeated colour
survives between the idempotent and the crossing product. -/
private theorem mul_orderedProdEval_Q_mul_of_commute {E X z : QuiverHeckeAlgebra P (m + 1)}
    {r s : ℕ} (hij : i ≠ j) (ha : A.cartan i j = 1 - m) (hc : Commute (dotAt P m s) X)
    (hz : ∀ a ≤ m - 1, E * dotAt P m r ^ a * X = if a = m - 1 then z else 0) :
    E * orderedProdEval (fun t => dotAt P m (![r, s] t)) (P.Q i j) * X =
      (P.t i j hij : k) • z := by
  have hΦ := map_Q_eq_smul (P := P) i j
    (evalBetween E X fun t => dotAt P m (![r, s] t))
    (fun b => z * dotAt P m s ^ b) hij (A.pos_of_cartan_eq_one_sub ha) ha
    fun a b hab => by
      rw [evalBetween_apply, orderedProdEval_mul_of_pairwise_commute fun _ _ _ => commute_dotAt _ _]
      simp only [orderedProdEval_X_pow, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← mul_assoc, mul_assoc, (hc.pow_left b).eq, ← mul_assoc, hz a hab, ite_mul, zero_mul]
  simpa only [evalBetween_apply, pow_zero, mul_one] using hΦ

/-- At the left end of the Serre complex, `d_0 η_0 = (-1)^(m-1) t_ij E_0`. -/
theorem serreDifferential_zero_mul_serreHomotopy_zero (hij : i ≠ j)
    (ha : A.cartan i j = 1 - m) :
    serreDifferential P m i j 0 * serreHomotopy P m i j 0 =
      ((-1) ^ (m - 1) * P.t i j hij : k) • serreIdempotent P m i j 0 := by
  have hm := A.pos_of_cartan_eq_one_sub ha
  have hQ : crossingAt P m 0 * crossingAt P m 0 * e (serreSequence m i j 0) =
      orderedProdEval (fun t => dotAt P m (![1, 0] t)) (P.Q i j) * e (serreSequence m i j 0) := by
    have h := psi_mul_self_mul_e (P := P) (n := m + 1) ⟨0, hm⟩ (serreSequence m i j 0)
    rw [crossingAt_of_lt P hm, h, serreSequence_apply, serreSequence_apply, ite_eq_left rfl,
      ite_eq_right (by simp), P.orderedProdEval_Q_swap (commute_y _ _)]
    congr 3
    funext t
    fin_cases t <;> simp [dotAt, hm]
  have hc : Commute (dotAt P m 0) (ascendingProd (crossingAt P m) m 1) :=
    commute_ascendingProd fun s hs h₁ => commute_dotAt_crossingAt 0 s hs (by omega) (by omega)
  rw [serreDifferential_mul_serreHomotopy_eq i j hm,
    (isSerreCrossings P i j).descendingProd_ascendingProd_zero hm, hQ,
    serreIdempotent_mul_orderedProdEval_mul_e, mul_orderedProdEval_Q_mul_of_commute hij ha hc
      (fun a hab => serreIdempotent_mul_dotAt_ascendingProd i j hm hab),
    smul_mul_assoc, mul_assoc, (isIdempotentElem_serreIdempotent i j 0).eq, smul_neg_one_pow_mul]

/-- At the right end of the Serre complex, `η_(m-1) d_(m-1) = t_ij E_m`. -/
theorem serreHomotopy_mul_serreDifferential_last {n : ℕ} (hij : i ≠ j)
    (ha : A.cartan i j = 1 - (n + 1 : ℕ)) :
    serreHomotopy P (n + 1) i j n * serreDifferential P (n + 1) i j n =
      (P.t i j hij : k) • serreIdempotent P (n + 1) i j (n + 1) := by
  have hn : n < n + 1 := Nat.lt_succ_self n
  have hQ : crossingAt P (n + 1) n * crossingAt P (n + 1) n *
      e (serreSequence (n + 1) i j (n + 1)) =
      orderedProdEval (fun t => dotAt P (n + 1) (![n, n + 1] t)) (P.Q i j) *
        e (serreSequence (n + 1) i j (n + 1)) := by
    have h := psi_mul_self_mul_e (P := P) (n := n + 1 + 1) ⟨n, hn⟩
      (serreSequence (n + 1) i j (n + 1))
    rw [crossingAt_of_lt P hn, h, serreSequence_apply, serreSequence_apply, ite_eq_left rfl,
      ite_eq_right (by simp)]
    congr 3
    funext t
    fin_cases t <;> simp [dotAt]
  have hc : Commute (dotAt P (n + 1) (n + 1)) (descendingProd (crossingAt P (n + 1)) n) :=
    commute_descendingProd fun s hs =>
      commute_dotAt_crossingAt _ s (by omega) (by omega) (by omega)
  rw [serreHomotopy_mul_serreDifferential_eq i j hn,
    (isSerreCrossings P i j).ascendingProd_descendingProd_last rfl, hQ,
    serreIdempotent_mul_orderedProdEval_mul_e, mul_orderedProdEval_Q_mul_of_commute hij ha hc,
    smul_mul_assoc, (isIdempotentElem_serreIdempotent i j _).eq]
  intro a hab
  simpa only [Nat.add_sub_cancel] using
    serreIdempotent_mul_dotAt_descendingProd (P := P) i j (l := n + 1) le_rfl hab

/-- The failure of the braid relation at the strand of colour `j`, in terms of the braid
polynomial of `i` and `j`. -/
private theorem braid_mul_e_serreSequence {l : ℕ} (hl : l + 1 < m) :
    (crossingAt P m (l + 1) * crossingAt P m l * crossingAt P m (l + 1) -
      crossingAt P m l * crossingAt P m (l + 1) * crossingAt P m l) *
        e (serreSequence m i j (l + 1)) =
    orderedProdEval (fun t => dotAt P m (![l, l + 2, l + 1] t)) (P.braidPolynomial i j) *
      e (serreSequence m i j (l + 1)) := by
  have h := psi_braid (P := P) (n := m + 1) (r := ⟨l, by omega⟩) (s := ⟨l + 1, hl⟩) rfl
    (serreSequence m i j (l + 1))
  rw [crossingAt_of_lt P hl, crossingAt_of_lt P (by omega), h]
  simp only [serreSequence_apply, show l ≠ l + 1 by omega, show l + 1 + 1 ≠ l + 1 by omega,
    ite_true, ite_false]
  congr 3
  funext t
  fin_cases t <;> simp [dotAt, show l < m + 1 by omega, show l < m by omega,
    show l + 2 < m + 1 by omega]

/-- At an interior position of the Serre complex,
`d_(l+1) η_(l+1) = η_l d_l + (-1)^(m-l-2) t_ij E_(l+1)`: this is the braid relation at the strand
of colour `j`. -/
theorem serreDifferential_mul_serreHomotopy_sub {l : ℕ} (hij : i ≠ j)
    (ha : A.cartan i j = 1 - m) (hl : l + 1 < m) :
    serreDifferential P m i j (l + 1) * serreHomotopy P m i j (l + 1) -
      serreHomotopy P m i j l * serreDifferential P m i j l =
      ((-1) ^ (m - (l + 2)) * P.t i j hij : k) • serreIdempotent P m i j (l + 1) := by
  have hc : Commute (dotAt P m (l + 1))
      (descendingProd (crossingAt P m) l * ascendingProd (crossingAt P m) m (l + 2)) :=
    (commute_descendingProd fun s hs =>
      commute_dotAt_crossingAt _ s (by omega) (by omega) (by omega)).mul_right
    (commute_ascendingProd fun s hs h₁ => commute_dotAt_crossingAt _ s hs (by omega) (by omega))
  have hΦ := map_braidPolynomial_eq_smul i j (P := P)
    (evalBetween (serreIdempotent P m i j (l + 1))
      (descendingProd (crossingAt P m) l * ascendingProd (crossingAt P m) m (l + 2))
      fun t => dotAt P m (![l, l + 2, l + 1] t))
    (fun q => (-1) ^ (m - (l + 2)) * serreIdempotent P m i j (l + 1) * dotAt P m (l + 1) ^ q)
    hij hl ha
    fun q c b hbc => by
      have hd := mul_pow_mul_pow_mul_descendingProd_mul_ascendingProd
        (p := crossingAt P m) (q := dotAt P m) (κ := sameColorAt P m)
        (D := serreIdempotent P m i j (l + 1)) hl commute_dotAt commute_dotAt_sameColorAt
        commute_dotAt_crossingAt (fun r s hr hs => (isSerreCrossings P i j).distant hr hs)
        dotAt_succ_mul_crossingAt dotAt_mul_crossingAt
        (fun s hs h₀ h₁ => serreIdempotent_mul_crossingAt i j hl.le hs h₁ (by omega))
        (fun s hs h₀ h₁ => serreIdempotent_mul_sameColorAt i j hs h₁ (by omega)) hbc
      rw [evalBetween_apply,
        orderedProdEval_mul_of_pairwise_commute fun _ _ _ => commute_dotAt _ _,
        orderedProdEval_mul_of_pairwise_commute fun _ _ _ => commute_dotAt _ _]
      simp only [orderedProdEval_X_pow, Matrix.cons_val]
      rw [((commute_dotAt (l + 2) l).pow_pow c b).eq,
        (((commute_dotAt (l + 1) l).pow_pow q b).mul_right
          ((commute_dotAt (l + 1) (l + 2)).pow_pow q c)).eq,
        ← mul_assoc _ _ (dotAt P m (l + 1) ^ q), mul_assoc _ (dotAt P m (l + 1) ^ q),
        (hc.pow_left q).eq, ← mul_assoc, ← mul_assoc (serreIdempotent P m i j (l + 1)), hd, ite_mul,
        zero_mul]
  have hX := (isSerreCrossings P i j).descendingProd_ascendingProd_sub hl
  rw [braid_mul_e_serreSequence hl, serreIdempotent_mul_orderedProdEval_mul_e, ← evalBetween_apply,
    hΦ, pow_zero, mul_one] at hX
  rw [serreDifferential_mul_serreHomotopy_eq i j hl,
    serreHomotopy_mul_serreDifferential_eq i j (by omega), ← sub_mul, hX,
    smul_mul_assoc, mul_assoc, (isIdempotentElem_serreIdempotent i j _).eq, smul_neg_one_pow_mul]

variable (P m) in
/-- The normalized contracting homotopy `(-1)^(l+m+1) t_ij⁻¹ η_l` of the Serre complex. -/
def serreNormalizedHomotopy (hij : i ≠ j) (l : ℕ) : QuiverHeckeAlgebra P (m + 1) :=
  ((-1) ^ (l + m + 1) * ↑(P.t i j hij)⁻¹ : k) • serreHomotopy P m i j l

theorem serreNormalizedHomotopy_def (hij : i ≠ j) (l : ℕ) :
    serreNormalizedHomotopy P m hij l =
      ((-1) ^ (l + m + 1) * ↑(P.t i j hij)⁻¹ : k) • serreHomotopy P m i j l := (rfl)

@[simp]
theorem serreNormalizedHomotopy_mul_serreIdempotent (hij : i ≠ j) (l : ℕ) :
    serreNormalizedHomotopy P m hij l * serreIdempotent P m i j l =
      serreNormalizedHomotopy P m hij l := by
  rw [serreNormalizedHomotopy, smul_mul_assoc, serreHomotopy_mul_serreIdempotent]

/-- The normalized homotopy is supported on the Serre idempotent at `l + 1` on the left. -/
@[simp]
theorem serreIdempotent_mul_serreNormalizedHomotopy (hij : i ≠ j) (l : ℕ) :
    serreIdempotent P m i j (l + 1) * serreNormalizedHomotopy P m hij l =
      serreNormalizedHomotopy P m hij l := by
  rw [serreNormalizedHomotopy_def, mul_smul_comm, serreIdempotent_mul_serreHomotopy]

/-- The normalized homotopy vanishes outside the Serre complex. -/
@[simp]
theorem serreNormalizedHomotopy_of_le (hij : i ≠ j) {l : ℕ} (h : m ≤ l) :
    serreNormalizedHomotopy P m hij l = 0 := by
  rw [serreNormalizedHomotopy_def, serreHomotopy_of_le i j h, smul_zero]

/-- The normalized homotopies compose to zero. -/
@[simp]
theorem serreNormalizedHomotopy_mul_serreNormalizedHomotopy (hij : i ≠ j) (l : ℕ) :
    serreNormalizedHomotopy P m hij (l + 1) * serreNormalizedHomotopy P m hij l = 0 := by
  rw [serreNormalizedHomotopy, serreNormalizedHomotopy, smul_mul_smul_comm,
    serreHomotopy_mul_serreHomotopy, smul_zero]

/-- The contraction identity at the left end of the Serre complex. -/
theorem serreDifferential_zero_mul_serreNormalizedHomotopy_zero (hij : i ≠ j)
    (ha : A.cartan i j = 1 - m) :
    serreDifferential P m i j 0 * serreNormalizedHomotopy P m hij 0 =
      serreIdempotent P m i j 0 := by
  have hm := A.pos_of_cartan_eq_one_sub ha
  have hs : (-1 : k) ^ (0 + m + 1) * (-1) ^ (m - 1) = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨m, by omega⟩
  rw [serreNormalizedHomotopy, mul_smul_comm, serreDifferential_zero_mul_serreHomotopy_zero hij ha,
    smul_smul, mul_mul_mul_comm, hs, Units.inv_mul, one_mul, one_smul]

/-- The contraction identity at the other positions of the Serre complex. -/
theorem serreDifferential_mul_serreNormalizedHomotopy_add (hij : i ≠ j)
    (ha : A.cartan i j = 1 - m) (l : ℕ) :
    serreDifferential P m i j (l + 1) * serreNormalizedHomotopy P m hij (l + 1) +
        serreNormalizedHomotopy P m hij l * serreDifferential P m i j l =
      serreIdempotent P m i j (l + 1) := by
  rw [serreNormalizedHomotopy, serreNormalizedHomotopy, mul_smul_comm, smul_mul_assoc]
  rcases lt_trichotomy (l + 1) m with h | rfl | h
  · have hs : (-1 : k) ^ (l + 1 + m + 1) * (-1) ^ (m - (l + 2)) = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow ⟨m, by omega⟩
    have hs' : (-1 : k) ^ (l + m + 1) = -(-1) ^ (l + 1 + m + 1) := by ring
    rw [hs', neg_mul, neg_smul, ← sub_eq_add_neg, ← smul_sub,
      serreDifferential_mul_serreHomotopy_sub hij ha h, smul_smul, mul_mul_mul_comm, hs,
      Units.inv_mul, one_mul, one_smul]
  · have hs : (-1 : k) ^ (l + (l + 1) + 1) = 1 := Even.neg_one_pow ⟨l + 1, by omega⟩
    rw [serreDifferential_of_le i j le_rfl, zero_mul, smul_zero, zero_add,
      serreHomotopy_mul_serreDifferential_last hij ha, smul_smul, hs, one_mul, Units.inv_mul,
      one_smul]
  · rw [serreDifferential_of_le i j h.le, serreDifferential_of_le i j (by omega),
      serreIdempotent_of_lt P i j h]
    simp

end Homotopy

/-! ### The Serre decomposition -/

variable {i j}

variable (P m) in
/-- **The Serre decomposition.** Let `a_ij = 1 - m` and `R` the quiver Hecke algebra on `m + 1`
strands. Right multiplication by the sum of the Serre differential and its normalized contracting
homotopy is an isomorphism of left `R`-modules

`⨁_(l even) R E_l ≃ ⨁_(l odd) R E_l`, `E_l = e(i^(l) j i^(m-l))`, `0 ≤ l ≤ m`,

whose inverse is given by the same formula. -/
def serreEquiv (ha : A.cartan i j = 1 - m) :
    (∀ a : {a : Fin (m + 1) // Even (a : ℕ)},
      (Ideal.span {serreIdempotent P m i j a} : Ideal (QuiverHeckeAlgebra P (m + 1)))) ≃ₗ[
        QuiverHeckeAlgebra P (m + 1)]
      (∀ b : {b : Fin (m + 1) // Odd (b : ℕ)},
        (Ideal.span {serreIdempotent P m i j b} : Ideal (QuiverHeckeAlgebra P (m + 1)))) :=
  have hij := A.ne_of_cartan_eq_one_sub ha
  evenOddSpanSingletonLinearEquiv (serreDifferential_mul_serreIdempotent i j)
    (serreNormalizedHomotopy_mul_serreIdempotent hij)
    (fun _ => serreIdempotent_of_lt P i j)
    (serreDifferential_mul_serreDifferential i j)
    (serreNormalizedHomotopy_mul_serreNormalizedHomotopy hij)
    (serreDifferential_zero_mul_serreNormalizedHomotopy_zero hij ha)
    (serreDifferential_mul_serreNormalizedHomotopy_add hij ha)

@[simp]
theorem coe_serreEquiv_apply (ha : A.cartan i j = 1 - m)
    (x : ∀ a : {a : Fin (m + 1) // Even (a : ℕ)},
      (Ideal.span {serreIdempotent P m i j a} : Ideal (QuiverHeckeAlgebra P (m + 1))))
    (b : {b : Fin (m + 1) // Odd (b : ℕ)}) :
    (serreEquiv P m ha x b : QuiverHeckeAlgebra P (m + 1)) =
      ∑ a, (x a : QuiverHeckeAlgebra P (m + 1)) *
        splitComplexEntry (serreDifferential P m i j)
          (serreNormalizedHomotopy P m (A.ne_of_cartan_eq_one_sub ha)) a b :=
  coe_evenOddSpanSingletonLinearEquiv_apply ..

@[simp]
theorem coe_serreEquiv_symm_apply (ha : A.cartan i j = 1 - m)
    (y : ∀ b : {b : Fin (m + 1) // Odd (b : ℕ)},
      (Ideal.span {serreIdempotent P m i j b} : Ideal (QuiverHeckeAlgebra P (m + 1))))
    (a : {a : Fin (m + 1) // Even (a : ℕ)}) :
    ((serreEquiv P m ha).symm y a : QuiverHeckeAlgebra P (m + 1)) =
      ∑ b, (y b : QuiverHeckeAlgebra P (m + 1)) *
        splitComplexEntry (serreDifferential P m i j)
          (serreNormalizedHomotopy P m (A.ne_of_cartan_eq_one_sub ha)) b a :=
  coe_evenOddSpanSingletonLinearEquiv_symm_apply ..

end

end TauCeti.KLR.QuiverHeckeAlgebra
