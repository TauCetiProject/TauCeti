/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.JetInterpolation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.NormNum.Prime
import TauCeti.LinearAlgebra.Matrix.PackedMatrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Double points of cubics and quartics near the exceptional counts

In degrees three and four, a few counts of double points lie next to the exceptions of the
Alexander–Hirschowitz theorem, the quartics through `5` points of the plane, `9` points of
three-space and `14` points of four-space, and the cubics through `7` points of four-space.
Brambilla and Ottaviani start the Horace induction in degrees three and four from these
neighbouring counts and from a few small cubic cases in the plane and in three-space: at each of
them, some configuration of double points has the expected rank.
This file proves these facts in affine first-jet form. For each listed quadruple `(r, d, q, ρ)`,
there are `q` distinct points of `kʳ`, over every field `k` of characteristic zero, whose first-jet
matrix in degree `d` has rank `ρ = min ((r + d).choose d) (q (r + 1))`, the largest rank the
matrix can have (`TauCeti.rank_firstJetMatrix_le`):

* cubics, with `(r, q) = (2, 3), (2, 4), (3, 5)`, small cases in the plane and in three-space, and
  `(r, q) = (4, 6), (4, 8)`, the neighbours of the exception `(4, 7)`, with `ρ = 9, 10, 20, 30, 35`;
* quartics, with `(r, q) = (2, 4), (2, 6), (3, 8), (3, 10), (4, 13), (4, 15)`, the neighbours of
  the exceptions `(2, 5)`, `(3, 9)` and `(4, 14)`, with `ρ = 12, 15, 32, 35, 65, 70`.

The points have natural coordinates at most `3`. Their first-jet matrix `A` has natural entries,
and the bound `ρ ≤ rank A` is witnessed modulo the prime `101`: a square submatrix of size `ρ` of
`A` is invertible over `ZMod 101`, so `A` has rank at least `ρ` over every field of characteristic
zero (`Matrix.le_rank_map_intCast_of_isUnit_submatrix`). The submatrix keeps all the jet rows when
there are at most as many conditions as monomials, and all the monomial columns otherwise.

The pivot columns and the inverse modulo `101` of the submatrix are computed by an unverified
list-based row reduction; only the identity `C * B = 1` between the packed matrices
(`TauCeti.PackedMatrix`) of the inverse `C` and the submatrix `B`, checked by `decide +kernel`,
enters the proofs.

## Main results

* `TauCeti.exists_injective_rank_firstJetMatrix_eq_of_mem`: the eleven configurations above.

## References

* M. C. Brambilla, G. Ottaviani, *On the Alexander–Hirschowitz theorem*, J. Pure Appl. Algebra
  212 (2008), no. 5, 1229–1251, §§2, 5, 6.
-/

public section

namespace TauCeti

open MvPolynomial

/-! ### First-jet entries at monomials given by exponent functions -/

section Entries

variable {q r : ℕ}

/-- The entry of a first-jet matrix of natural numbers at the point `x` and the exponent `a`: the
value `x ^ a` of the monomial in the `none` row and its derivative `aⱼ x ^ (a - eⱼ)` in the
`some j` row. -/
private def jetEntry (x : Fin r → ℕ) (z : Option (Fin r)) (a : Fin r → ℕ) : ℕ :=
  match z with
  | none => ∏ l, x l ^ a l
  | some j => a j * ∏ l, x l ^ (a l - if j = l then 1 else 0)

/-- An exponent function of total degree at most `d`, replaced by `0` when it is larger. -/
private def truncExp (d : ℕ) (a : Fin r → ℕ) : Fin r → ℕ :=
  if ∑ j, a j ≤ d then a else 0

private theorem sum_truncExp_le (d : ℕ) (a : Fin r → ℕ) : ∑ j, truncExp d a j ≤ d := by
  unfold truncExp
  split_ifs with h
  · exact h
  · simp

/-- The column of the first-jet matrix in degree `d` of the exponent function `truncExp d a`. -/
private noncomputable def expCol (d : ℕ) (a : Fin r → ℕ) : {s : Fin r →₀ ℕ // s.degree ≤ d} :=
  ⟨Finsupp.equivFunOnFinite.symm (truncExp d a), by
    rw [Finsupp.degree_eq_sum]
    exact sum_truncExp_le d a⟩

/-- At the column `expCol d a`, the first-jet matrix of a configuration with natural coordinates
has the entries `jetEntry`, mapped to the coefficient ring. -/
private theorem firstJetMatrix_expCol {R : Type*} [CommSemiring R] (P : Fin q → Fin r → ℕ)
    (d : ℕ) (w : Fin q × Option (Fin r)) (a : Fin r → ℕ) :
    firstJetMatrix (fun i j ↦ (P i j : R)) d w (expCol d a) =
      (jetEntry (P w.1) w.2 (truncExp d a) : R) := by
  obtain ⟨i, z⟩ := w
  cases z with
  | none =>
    simp [expCol, jetEntry, Finsupp.prod_fintype]
  | some j =>
    simp only [firstJetMatrix_apply_some, expCol, jetEntry]
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    simp [Finsupp.single_apply]

end Entries

/-! ### Invertibility modulo a prime from packed certificates -/

section Certificate

variable {q r : ℕ}

/-- The first-jet matrix of a configuration with natural coordinates over a commutative ring is the
image of the integer first-jet matrix of the configuration. -/
private theorem map_firstJetMatrix_intCast {R : Type*} [CommRing R] (P : Fin q → Fin r → ℕ)
    (d : ℕ) : (firstJetMatrix (fun i j ↦ (P i j : ℤ)) d).map (Int.castRingHom R) =
      firstJetMatrix (fun i j ↦ (P i j : R)) d := by
  rw [firstJetMatrix_map]
  simp

/-- A packed matrix with a packed left inverse modulo `p` is invertible over `ZMod p`. -/
private theorem isUnit_toMatrix_of_mul_eq_one {p t : ℕ} [NeZero p] {g B : PackedMatrix p t}
    (h : g * B = 1) : IsUnit (PackedMatrix.toMatrix (ZMod p) B) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse
    (B := PackedMatrix.toMatrix (ZMod p) g) (by
      rw [← PackedMatrix.toMatrix_mul, h, PackedMatrix.toMatrix_one]))

/-- Swapping the two indices of the entry function of a packed matrix transposes its matrix. -/
private theorem toMatrix_ofFn_swap {p t : ℕ} [NeZero p] (f : ℕ → ℕ → ℕ) :
    PackedMatrix.toMatrix (ZMod p) (PackedMatrix.ofFn p t fun i k ↦ f k i) =
      (PackedMatrix.toMatrix (ZMod p) (PackedMatrix.ofFn p t f)).transpose := by
  ext i k
  simp

end Certificate

/-! ### Kernel computation of the certificates -/

section Computation

/-- One step of row reduction modulo the prime `p` at the column `c`. The state consists of the
rows without a pivot yet and of the pivot rows with their pivot columns. A row with a nonzero entry
in column `c` is scaled to have entry `1` there, and column `c` is cleared in all other rows. -/
private def reduceStep (p c : ℕ) (st : List (List ℕ) × List (ℕ × List ℕ)) :
    List (List ℕ) × List (ℕ × List ℕ) :=
  match st.1.span (fun row ↦ row.getD c 0 % p == 0) with
  | (_, []) => st
  | (pre, piv :: post) =>
    let s := piv.getD c 0 ^ (p - 2) % p
    let piv := piv.map (fun x ↦ s * x % p)
    let clear := fun row : List ℕ ↦
      let b := row.getD c 0 % p
      List.zipWith (fun x y ↦ (x + (p - b) * y) % p) row piv
    ((pre ++ post).map clear, st.2.map (fun x ↦ (x.1, clear x.2)) ++ [(c, piv)])

/-- Row reduction modulo `p` of the `t × w` matrix `B`, extended by the identity matrix of size
`t`: the list of pivot columns, and the rows of the transformation matrix in the same order. When
`B` has `t` pivots, the transformation matrix is the inverse modulo `p` of the submatrix of `B`
formed by the pivot columns. -/
private def reduceCert (p t w : ℕ) (B : ℕ → ℕ → ℕ) : List ℕ × List (List ℕ) :=
  let rows := (List.range t).map fun i ↦
    (List.range w).map (fun c ↦ B i c % p) ++ (List.range t).map fun k ↦ if i = k then 1 else 0
  let st := (List.range w).foldl (fun st c ↦ reduceStep p c st) (rows, [])
  (st.2.map Prod.fst, st.2.map fun x ↦ x.2.drop w)

/-- The exponent lists of length `r` and sum at most `d`. -/
private def boundedExps : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | r + 1, d => (List.range (d + 1)).flatMap fun e ↦ (boundedExps r (d - e)).map (e :: ·)

/-- The exponent function of the `c`-th exponent list of length `r` and sum at most `d`. -/
private def expOf (r d c : ℕ) : Fin r → ℕ :=
  fun j ↦ ((boundedExps r d).getD c []).getD j 0

/-- The configuration of `q` points of `ℕʳ` with coordinates read from a list of lists. -/
private def pointsOf (q r : ℕ) (pts : List (List ℕ)) : Fin q → Fin r → ℕ :=
  fun i j ↦ (pts.getD i []).getD j 0

/-- The jet row of index `ρ`: the point `ρ / (r + 1)` modulo `q`, and the value row or the
derivative row `ρ % (r + 1) - 1`. -/
private def rowOf (q r : ℕ) (hq : 0 < q) (ρ : ℕ) : Fin q × Option (Fin r) :=
  (⟨ρ / (r + 1) % q, Nat.mod_lt _ hq⟩,
    if h : 0 < ρ % (r + 1) ∧ ρ % (r + 1) - 1 < r then some ⟨ρ % (r + 1) - 1, h.2⟩ else none)

/-- The first-jet matrix of the configuration `pointsOf q r pts`, with rows indexed by `rowOf` and
columns by `expOf`. -/
private def jetTable (q r d : ℕ) (hq : 0 < q) (pts : List (List ℕ)) (ρ c : ℕ) : ℕ :=
  jetEntry (pointsOf q r pts (rowOf q r hq ρ).1) (rowOf q r hq ρ).2 (truncExp d (expOf r d c))

/-- The inverse matrix of a certificate, as a function of two natural indices. -/
private def certInv (cert : List ℕ × List (List ℕ)) (i k : ℕ) : ℕ :=
  (cert.2.getD i []).getD k 0

/-- The pivot columns of a certificate, as a function of a natural index. -/
private def certPiv (cert : List ℕ × List (List ℕ)) (k : ℕ) : ℕ :=
  cert.1.getD k 0

/-- The packed matrix of the entries of `jetTable` at the rows `ρ i` and the columns `c k` is, over
`ZMod p`, a square submatrix of the first-jet matrix. -/
private theorem toMatrix_ofFn_jetTable {q r d : ℕ} (p t : ℕ) [NeZero p] (hq : 0 < q)
    (pts : List (List ℕ)) (ρ c : ℕ → ℕ) :
    PackedMatrix.toMatrix (ZMod p)
        (PackedMatrix.ofFn p t fun i k ↦ jetTable q r d hq pts (ρ i) (c k)) =
      (firstJetMatrix (fun i j ↦ (pointsOf q r pts i j : ZMod p)) d).submatrix
        (fun i : Fin t ↦ rowOf q r hq (ρ i)) (fun k : Fin t ↦ expCol d (expOf r d (c k))) := by
  ext i k
  simp [jetTable, firstJetMatrix_expCol]

variable {K : Type*} [Field K] [CharZero K]

/-- A configuration with distinct natural points whose first-jet matrix has a square submatrix of
the maximal size `t` invertible modulo `101` attains the maximal rank `t` over `K`. -/
private theorem exists_rank_eq_of_isUnit {q r d t : ℕ} {pts : List (List ℕ)}
    (hinj : Function.Injective (pointsOf q r pts)) (ht : min ((d + r).choose r) (q * (r + 1)) = t)
    (e : Fin t → Fin q × Option (Fin r)) (c : Fin t → {s : Fin r →₀ ℕ // s.degree ≤ d})
    (h : IsUnit ((firstJetMatrix (fun i j ↦ (pointsOf q r pts i j : ZMod 101)) d).submatrix e c)) :
    ∃ P : Fin q → Fin r → K, Function.Injective P ∧ (firstJetMatrix P d).rank = t := by
  have : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  refine ⟨fun i j ↦ (pointsOf q r pts i j : K), (Nat.cast_injective.comp_left).comp hinj,
    le_antisymm ?_ ?_⟩
  · simpa [ht] using rank_firstJetMatrix_le (fun i j ↦ (pointsOf q r pts i j : K)) d
  · rw [← map_firstJetMatrix_intCast] at h ⊢
    exact Matrix.le_rank_map_intCast_of_isUnit_submatrix _ e c h

/-- A configuration whose first-jet matrix has a square submatrix of size `t` with all the jet
rows, certified invertible modulo `101` by `cert`, attains the maximal rank `t`. -/
private theorem exists_rank_eq_of_cert_rows {q r d t : ℕ} (hq : 0 < q) (pts : List (List ℕ))
    (cert : List ℕ × List (List ℕ)) (hinj : Function.Injective (pointsOf q r pts))
    (ht : min ((d + r).choose r) (q * (r + 1)) = t)
    (hcert : PackedMatrix.ofFn 101 t (certInv cert) *
      PackedMatrix.ofFn 101 t (fun i k ↦ jetTable q r d hq pts i (certPiv cert k)) = 1) :
    ∃ P : Fin q → Fin r → K, Function.Injective P ∧ (firstJetMatrix P d).rank = t := by
  have h := isUnit_toMatrix_of_mul_eq_one hcert
  rw [toMatrix_ofFn_jetTable 101 t hq pts (fun i ↦ i) (certPiv cert)] at h
  exact exists_rank_eq_of_isUnit hinj ht _ _ h

/-- A configuration whose first-jet matrix has a square submatrix of size `t` with all the
monomial columns, certified invertible modulo `101` by `cert` applied to its transpose, attains
the maximal rank `t`. -/
private theorem exists_rank_eq_of_cert_cols {q r d t : ℕ} (hq : 0 < q) (pts : List (List ℕ))
    (cert : List ℕ × List (List ℕ)) (hinj : Function.Injective (pointsOf q r pts))
    (ht : min ((d + r).choose r) (q * (r + 1)) = t)
    (hcert : PackedMatrix.ofFn 101 t (certInv cert) *
      PackedMatrix.ofFn 101 t (fun i k ↦ jetTable q r d hq pts (certPiv cert k) i) = 1) :
    ∃ P : Fin q → Fin r → K, Function.Injective P ∧ (firstJetMatrix P d).rank = t := by
  have h := isUnit_toMatrix_of_mul_eq_one hcert
  rw [toMatrix_ofFn_swap (fun k i ↦ jetTable q r d hq pts (certPiv cert k) i),
    toMatrix_ofFn_jetTable 101 t hq pts (certPiv cert) (fun i ↦ i), Matrix.isUnit_transpose] at h
  exact exists_rank_eq_of_isUnit hinj ht _ _ h

end Computation

/-! ### The configurations -/

section Configurations

/- Each configuration is a list of points of `ℕʳ`. Its certificate is the row reduction modulo
`101` of the first-jet matrix, or of its transpose when there are more conditions than monomials.
The certificates are evaluated by the kernel inside `decide +kernel`. -/

private def pts233 : List (List ℕ) := [[1, 0], [1, 1], [2, 0]]

private def cert233 : List ℕ × List (List ℕ) :=
  reduceCert 101 9 10 (jetTable 3 2 3 (by norm_num) pts233)

private def pts234 : List (List ℕ) := [[0, 1], [0, 2], [1, 2], [2, 2]]

private def cert234 : List ℕ × List (List ℕ) :=
  reduceCert 101 10 12 (fun c ρ ↦ jetTable 4 2 3 (by norm_num) pts234 ρ c)

private def pts335 : List (List ℕ) := [[0, 1, 2], [0, 2, 1], [1, 0, 1], [2, 0, 2], [2, 1, 2]]

private def cert335 : List ℕ × List (List ℕ) :=
  reduceCert 101 20 20 (jetTable 5 3 3 (by norm_num) pts335)

private def pts436 : List (List ℕ) :=
  [[0, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 1], [0, 1, 1, 0], [1, 0, 0, 0], [1, 0, 0, 1]]

private def cert436 : List ℕ × List (List ℕ) :=
  reduceCert 101 30 35 (jetTable 6 4 3 (by norm_num) pts436)

private def pts438 : List (List ℕ) :=
  [[0, 0, 0, 0], [0, 0, 1, 0], [0, 0, 1, 1], [0, 1, 1, 1], [1, 0, 0, 1], [1, 0, 1, 0],
    [1, 1, 0, 1], [1, 1, 1, 0]]

private def cert438 : List ℕ × List (List ℕ) :=
  reduceCert 101 35 40 (fun c ρ ↦ jetTable 8 4 3 (by norm_num) pts438 ρ c)

private def pts244 : List (List ℕ) := [[0, 2], [1, 1], [1, 2], [2, 1]]

private def cert244 : List ℕ × List (List ℕ) :=
  reduceCert 101 12 15 (jetTable 4 2 4 (by norm_num) pts244)

private def pts246 : List (List ℕ) := [[0, 1], [0, 2], [0, 3], [1, 0], [2, 3], [3, 3]]

private def cert246 : List ℕ × List (List ℕ) :=
  reduceCert 101 15 18 (fun c ρ ↦ jetTable 6 2 4 (by norm_num) pts246 ρ c)

private def pts348 : List (List ℕ) :=
  [[0, 1, 2], [0, 2, 1], [1, 0, 0], [1, 1, 0], [2, 0, 1], [2, 1, 0], [2, 2, 0], [2, 2, 2]]

private def cert348 : List ℕ × List (List ℕ) :=
  reduceCert 101 32 35 (jetTable 8 3 4 (by norm_num) pts348)

private def pts3410 : List (List ℕ) :=
  [[0, 0, 1], [0, 2, 1], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 1, 1], [1, 2, 1], [2, 1, 0],
    [2, 1, 1], [2, 2, 2]]

private def cert3410 : List ℕ × List (List ℕ) :=
  reduceCert 101 35 40 (fun c ρ ↦ jetTable 10 3 4 (by norm_num) pts3410 ρ c)

private def pts4413 : List (List ℕ) :=
  [[0, 2, 1, 0], [0, 2, 1, 2], [1, 0, 0, 2], [1, 0, 1, 1], [1, 1, 2, 1], [1, 1, 2, 2],
    [1, 2, 0, 1], [2, 0, 1, 2], [2, 0, 2, 2], [2, 1, 0, 1], [2, 1, 0, 2], [2, 1, 1, 2],
    [2, 1, 2, 1]]

private def cert4413 : List ℕ × List (List ℕ) :=
  reduceCert 101 65 70 (jetTable 13 4 4 (by norm_num) pts4413)

private def pts4415 : List (List ℕ) :=
  [[0, 2, 0, 2], [1, 0, 0, 0], [1, 0, 0, 2], [1, 0, 2, 0], [1, 1, 0, 2], [1, 1, 1, 0],
    [1, 1, 1, 2], [1, 2, 0, 0], [1, 2, 1, 2], [1, 2, 2, 0], [2, 0, 1, 0], [2, 1, 0, 0],
    [2, 2, 0, 2], [2, 2, 2, 0], [2, 2, 2, 1]]

private def cert4415 : List ℕ × List (List ℕ) :=
  reduceCert 101 70 75 (fun c ρ ↦ jetTable 15 4 4 (by norm_num) pts4415 ρ c)

end Configurations

variable {K : Type*} [Field K] [CharZero K]

/-! ### The configurations attain the maximal rank -/

private theorem exists_rank_eq_233 :
    ∃ P : Fin 3 → Fin 2 → K, Function.Injective P ∧ (firstJetMatrix P 3).rank = 9 :=
  exists_rank_eq_of_cert_rows (by norm_num) pts233 cert233 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem exists_rank_eq_234 :
    ∃ P : Fin 4 → Fin 2 → K, Function.Injective P ∧ (firstJetMatrix P 3).rank = 10 :=
  exists_rank_eq_of_cert_cols (by norm_num) pts234 cert234 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem exists_rank_eq_335 :
    ∃ P : Fin 5 → Fin 3 → K, Function.Injective P ∧ (firstJetMatrix P 3).rank = 20 :=
  exists_rank_eq_of_cert_rows (by norm_num) pts335 cert335 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem exists_rank_eq_436 :
    ∃ P : Fin 6 → Fin 4 → K, Function.Injective P ∧ (firstJetMatrix P 3).rank = 30 :=
  exists_rank_eq_of_cert_rows (by norm_num) pts436 cert436 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem exists_rank_eq_438 :
    ∃ P : Fin 8 → Fin 4 → K, Function.Injective P ∧ (firstJetMatrix P 3).rank = 35 :=
  exists_rank_eq_of_cert_cols (by norm_num) pts438 cert438 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem exists_rank_eq_244 :
    ∃ P : Fin 4 → Fin 2 → K, Function.Injective P ∧ (firstJetMatrix P 4).rank = 12 :=
  exists_rank_eq_of_cert_rows (by norm_num) pts244 cert244 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem exists_rank_eq_246 :
    ∃ P : Fin 6 → Fin 2 → K, Function.Injective P ∧ (firstJetMatrix P 4).rank = 15 :=
  exists_rank_eq_of_cert_cols (by norm_num) pts246 cert246 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem exists_rank_eq_348 :
    ∃ P : Fin 8 → Fin 3 → K, Function.Injective P ∧ (firstJetMatrix P 4).rank = 32 :=
  exists_rank_eq_of_cert_rows (by norm_num) pts348 cert348 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem exists_rank_eq_3410 :
    ∃ P : Fin 10 → Fin 3 → K, Function.Injective P ∧ (firstJetMatrix P 4).rank = 35 :=
  exists_rank_eq_of_cert_cols (by norm_num) pts3410 cert3410 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem exists_rank_eq_4413 :
    ∃ P : Fin 13 → Fin 4 → K, Function.Injective P ∧ (firstJetMatrix P 4).rank = 65 :=
  exists_rank_eq_of_cert_rows (by norm_num) pts4413 cert4413 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem exists_rank_eq_4415 :
    ∃ P : Fin 15 → Fin 4 → K, Function.Injective P ∧ (firstJetMatrix P 4).rank = 70 :=
  exists_rank_eq_of_cert_cols (by norm_num) pts4415 cert4415 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Over every field of characteristic zero, for each listed quadruple `(r, d, q, ρ)` there are
`q` distinct points of `Kʳ` whose first-jet matrix in degree `d` has rank `ρ`. In every case
`ρ = min ((r + d).choose d) (q (r + 1))`: when `ρ = q (r + 1)` the values and first derivatives
at the points can be prescribed in degree at most `d`, and when `ρ = (r + d).choose d` no nonzero
polynomial of degree at most `d` vanishes together with its first derivatives at all of them. The
quartic counts and the cubic counts in four-space are the neighbours of the exceptional counts of
the Alexander–Hirschowitz theorem in degrees three and four; the cubic counts in the plane and in
three-space are small cases of the induction for cubics (Brambilla–Ottaviani, §§5, 6). -/
theorem exists_injective_rank_firstJetMatrix_eq_of_mem :
    ∀ t ∈ [(2, 3, 3, 9), (2, 3, 4, 10), (3, 3, 5, 20), (4, 3, 6, 30), (4, 3, 8, 35),
      (2, 4, 4, 12), (2, 4, 6, 15), (3, 4, 8, 32), (3, 4, 10, 35), (4, 4, 13, 65),
      (4, 4, 15, 70)],
      ∃ P : Fin t.2.2.1 → Fin t.1 → K,
        Function.Injective P ∧ (firstJetMatrix P t.2.1).rank = t.2.2.2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨exists_rank_eq_233, exists_rank_eq_234, exists_rank_eq_335, exists_rank_eq_436,
    exists_rank_eq_438, exists_rank_eq_244, exists_rank_eq_246, exists_rank_eq_348,
    exists_rank_eq_3410, exists_rank_eq_4413, exists_rank_eq_4415⟩

end TauCeti
