/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.LinearAlgebra.Matrix.InverseCertificate
public import TauCeti.LinearAlgebra.Matrix.PackedMatrix
public import TauCeti.RingTheory.MvPolynomial.JetInterpolation
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD

/-!
# Kernel-checked rank certificates for first-jet matrices

A configuration of `q` points of `ℕʳ` is given by a list of lists of coordinates
(`TauCeti.JetCertificate.points`). Its first-jet matrix in degree `d` has natural entries, and this
file lays it out as a function of two natural indices (`TauCeti.JetCertificate.table`): the row
`ρ` is the value row (`ρ % (r + 1) = 0`) or a derivative row at the point `ρ / (r + 1)`
(`TauCeti.JetCertificate.rowOf`), and the column `c` is the `c`-th exponent function of total
degree at most `d` (`TauCeti.JetCertificate.expOf`). The kernel evaluates these tables, so a
certificate computed by `TauCeti.InverseCertificate.compute` can be checked by `decide +kernel` as
an identity between packed matrices modulo a prime `p`.

Such an identity makes a square submatrix of the first-jet matrix invertible over `ZMod p`
(`TauCeti.JetCertificate.toMatrix_ofFn_table`), and then the configuration attains that rank over
every field of characteristic zero (`TauCeti.rank_firstJetMatrix_eq_of_isUnit_submatrix`). When
the columns are the monomials of degree exactly `d`, listed by
`TauCeti.JetCertificate.homogeneousCols`, the rows of the certificate kill the forms of degree `d`
over every field of characteristic zero
(`TauCeti.eq_zero_of_isUnit_submatrix_firstJetMatrix`).

## Main results

* `TauCeti.JetCertificate.firstJetMatrix_expCol`: the entries of a first-jet matrix with natural
  coordinates at the column of an exponent function.
* `TauCeti.JetCertificate.toMatrix_ofFn_table`: the packed matrix of entries of the table is a
  square submatrix of the first-jet matrix over `ZMod p`.
* `TauCeti.JetCertificate.exists_rank_eq_of_cert_rows`,
  `TauCeti.JetCertificate.exists_rank_eq_of_cert_cols`: a certificate modulo a prime for a square
  submatrix of the maximal size, with all the jet rows or all the monomial columns, gives distinct
  points of every field of characteristic zero at which the first-jet matrix has maximal rank.
* `TauCeti.JetCertificate.homogeneousCols`, `TauCeti.JetCertificate.sum_expOf_homogeneousCols`:
  the columns of the table at the monomials of degree exactly `d`.
* `TauCeti.JetCertificate.eq_zero_of_cert`: a certificate modulo a prime for a square submatrix on
  the monomials of degree exactly `d` kills the forms of degree `d` whose first-jet entries vanish
  at its rows, over every field of characteristic zero.
-/

public section

namespace TauCeti

namespace JetCertificate

open MvPolynomial

/-! ### First-jet entries at monomials given by exponent functions -/

section Entries

variable {q r : ℕ}

/-- The entry of a first-jet matrix of natural numbers at the point `x` and the exponent `a`: the
value `x ^ a` of the monomial in the `none` row and its derivative `aⱼ x ^ (a - eⱼ)` in the
`some j` row (`entry_none`, `entry_some`). The products are written with `Nat.prodRange` and the
operations of `ℕ` themselves, which the kernel evaluates in few steps. -/
@[expose]
def entry (x : Fin r → ℕ) (z : Option (Fin r)) (a : Fin r → ℕ) : ℕ :=
  match z with
  | none => Nat.prodRange (fun l ↦ if h : l < r then Nat.pow (x ⟨l, h⟩) (a ⟨l, h⟩) else 1) r
  | some j => Nat.mul (a j) (Nat.prodRange (fun l ↦
      if h : l < r then Nat.pow (x ⟨l, h⟩) (Nat.sub (a ⟨l, h⟩) (if j.val = l then 1 else 0))
      else 1) r)

/-- In the value row, `entry` is the value `x ^ a` of the monomial. -/
@[simp]
theorem entry_none (x : Fin r → ℕ) (a : Fin r → ℕ) : entry x none a = ∏ l, x l ^ a l := by
  rw [Finset.prod_fin_eq_prod_range, ← Nat.prodRange_eq_prod_range]
  simp only [entry, Nat.pow_eq]

/-- In the derivative row of `j`, `entry` is the derivative `aⱼ x ^ (a - eⱼ)` of the monomial. -/
@[simp]
theorem entry_some (x : Fin r → ℕ) (j : Fin r) (a : Fin r → ℕ) :
    entry x (some j) a = a j * ∏ l, x l ^ (a l - if j = l then 1 else 0) := by
  rw [Finset.prod_fin_eq_prod_range, ← Nat.prodRange_eq_prod_range]
  simp only [entry, Nat.mul_eq, Nat.sub_eq, Nat.pow_eq, Fin.ext_iff]

/-- An exponent function of total degree at most `d`, replaced by `0` when it is larger. The total
degree is written with `Nat.sumRange`, which the kernel evaluates in few steps (`truncExp_def`). -/
@[expose]
def truncExp (d : ℕ) (a : Fin r → ℕ) : Fin r → ℕ :=
  if Nat.sumRange (fun l ↦ if h : l < r then a ⟨l, h⟩ else 0) r ≤ d then a else 0

/-- `truncExp d a` is `a` when its total degree `∑ j, a j` is at most `d`, and `0` otherwise. -/
theorem truncExp_def (d : ℕ) (a : Fin r → ℕ) :
    truncExp d a = if ∑ j, a j ≤ d then a else 0 := by
  unfold truncExp
  rw [Nat.sumRange_eq_sum_range, ← Finset.sum_fin_eq_sum_range]

/-- The exponent function `truncExp d a` has total degree at most `d`. -/
theorem sum_truncExp_le (d : ℕ) (a : Fin r → ℕ) : ∑ j, truncExp d a j ≤ d := by
  rw [truncExp_def]
  split_ifs with h
  · exact h
  · simp

/-- The column of the first-jet matrix in degree `d` of the exponent function `truncExp d a`. -/
noncomputable def expCol (d : ℕ) (a : Fin r → ℕ) : {s : Fin r →₀ ℕ // s.degree ≤ d} :=
  ⟨Finsupp.equivFunOnFinite.symm (truncExp d a), by
    rw [Finsupp.degree_eq_sum]
    exact sum_truncExp_le d a⟩

/-- The column `expCol d a` is the monomial of the exponent function `a` when `a` has total degree
exactly `d`, so its degree is then `d`. -/
theorem degree_expCol {d : ℕ} {a : Fin r → ℕ} (h : ∑ j, a j = d) :
    (expCol d a : Fin r →₀ ℕ).degree = d := by
  have hsum : ∑ j, truncExp d a j = d := by rw [truncExp_def, ite_eq_left h.le, h]
  simpa [expCol, Finsupp.degree_eq_sum] using hsum

/-- At the column `expCol d a`, the first-jet matrix of a configuration with natural coordinates
has the entries `entry`, mapped to the coefficient ring. -/
theorem firstJetMatrix_expCol {R : Type*} [CommSemiring R] (P : Fin q → Fin r → ℕ)
    (d : ℕ) (w : Fin q × Option (Fin r)) (a : Fin r → ℕ) :
    firstJetMatrix (fun i j ↦ (P i j : R)) d w (expCol d a) =
      (entry (P w.1) w.2 (truncExp d a) : R) := by
  obtain ⟨i, z⟩ := w
  cases z with
  | none =>
    simp [expCol, Finsupp.prod_fintype]
  | some j =>
    simp only [firstJetMatrix_apply_some, expCol, entry_some]
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    simp [Finsupp.single_apply, @eq_comm _ j]

end Entries

/-! ### First-jet tables indexed by natural numbers -/

section Table

/-- The exponent lists of length `r` and sum at most `d`. -/
@[expose]
def boundedExps : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | r + 1, d => (List.range (d + 1)).flatMap fun e ↦ (boundedExps r (d - e)).map (e :: ·)

/-- The exponent function of the `c`-th exponent list of length `r` and sum at most `d`. -/
@[expose]
def expOf (r d c : ℕ) : Fin r → ℕ :=
  fun j ↦ ((boundedExps r d).getD c []).getD j 0

/-- The indices `c` of the exponent lists in `boundedExps r d` of sum exactly `d`, that is, the
columns `expOf r d c` at the monomials of degree exactly `d` (`sum_expOf_homogeneousCols`). The sum
is written with `Nat.sumRange`, which the kernel evaluates in few steps. -/
@[expose]
def homogeneousCols (r d : ℕ) : List ℕ :=
  (List.range (boundedExps r d).length).filter fun c ↦
    Nat.beq (Nat.sumRange (fun j ↦ ((boundedExps r d).getD c []).getD j 0) r) d

/-- The columns listed by `homogeneousCols r d` are exponent functions of total degree `d`. -/
theorem sum_expOf_homogeneousCols {r d k : ℕ} (hk : k < (homogeneousCols r d).length) :
    ∑ j, expOf r d ((homogeneousCols r d).getD k 0) j = d := by
  have hmem := Nat.eq_of_beq_eq_true (List.mem_filter.1 (List.getElem_mem hk)).2
  rw [Nat.sumRange_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hmem
  rwa [List.getD_eq_getElem _ _ hk]

/-- The configuration of `q` points of `ℕʳ` with coordinates read from a list of lists. -/
@[expose]
def points (q r : ℕ) (pts : List (List ℕ)) : Fin q → Fin r → ℕ :=
  fun i j ↦ (pts.getD i []).getD j 0

/-- The jet row of index `ρ`: the point `ρ / (r + 1)` modulo `q`, and the value row or the
derivative row `ρ % (r + 1) - 1`. -/
@[expose]
def rowOf (q r : ℕ) (hq : 0 < q) (ρ : ℕ) : Fin q × Option (Fin r) :=
  (⟨ρ / (r + 1) % q, Nat.mod_lt _ hq⟩,
    if h : 0 < ρ % (r + 1) ∧ ρ % (r + 1) - 1 < r then some ⟨ρ % (r + 1) - 1, h.2⟩ else none)

/-- The first-jet matrix of the configuration `points q r pts`, with rows indexed by `rowOf` and
columns by `expOf`. -/
@[expose]
def table (q r d : ℕ) (hq : 0 < q) (pts : List (List ℕ)) (ρ c : ℕ) : ℕ :=
  entry (points q r pts (rowOf q r hq ρ).1) (rowOf q r hq ρ).2 (truncExp d (expOf r d c))

/-- The packed matrix of the entries of `table` at the rows `ρ i` and the columns `c k` is, over
`ZMod p`, a square submatrix of the first-jet matrix. -/
theorem toMatrix_ofFn_table {q r d : ℕ} (p t : ℕ) [NeZero p] (hq : 0 < q)
    (pts : List (List ℕ)) (ρ c : ℕ → ℕ) :
    PackedMatrix.toMatrix (ZMod p)
        (PackedMatrix.ofFn p t fun i k ↦ table q r d hq pts (ρ i) (c k)) =
      (firstJetMatrix (fun i j ↦ (points q r pts i j : ZMod p)) d).submatrix
        (fun i : Fin t ↦ rowOf q r hq (ρ i)) (fun k : Fin t ↦ expCol d (expOf r d (c k))) := by
  ext i k
  simp [table, firstJetMatrix_expCol]

end Table

/-! ### Maximal ranks from certificates -/

section Rank

variable {K : Type*} [Field K] [CharZero K]

/-- A configuration of distinct natural points whose first-jet matrix has a square submatrix of
the maximal size `t` invertible over a field `S` gives distinct points of `Kʳ` of rank `t`. -/
theorem exists_rank_eq_of_isUnit {S : Type*} [Field S] {q r d t : ℕ}
    {P : Fin q → Fin r → ℕ} (hinj : Function.Injective P)
    (ht : min ((d + r).choose r) (q * (r + 1)) = t)
    (e : Fin t → Fin q × Option (Fin r)) (c : Fin t → {s : Fin r →₀ ℕ // s.degree ≤ d})
    (h : IsUnit ((firstJetMatrix (fun i j ↦ (P i j : S)) d).submatrix e c)) :
    ∃ P' : Fin q → Fin r → K, Function.Injective P' ∧ (firstJetMatrix P' d).rank = t :=
  ⟨fun i j ↦ (P i j : K), (Nat.cast_injective.comp_left).comp hinj,
    rank_firstJetMatrix_eq_of_isUnit_submatrix P d (by simpa using ht.le) e c h⟩

variable (p : ℕ) [Fact p.Prime]

/-- A configuration whose first-jet matrix has a square submatrix of size `t` with all the jet
rows, certified invertible modulo the prime `p` by `cert`, attains the maximal rank `t`. -/
theorem exists_rank_eq_of_cert_rows {q r d t : ℕ} (hq : 0 < q) (pts : List (List ℕ))
    (cert : List ℕ × List ℕ) (hinj : Function.Injective (points q r pts))
    (ht : min ((d + r).choose r) (q * (r + 1)) = t)
    (hcert : PackedMatrix.ofFn p t (InverseCertificate.inverse p cert) *
      PackedMatrix.ofFn p t (fun i k ↦ table q r d hq pts i (InverseCertificate.pivot cert k)) =
        1) :
    ∃ P : Fin q → Fin r → K, Function.Injective P ∧ (firstJetMatrix P d).rank = t := by
  have h := PackedMatrix.isUnit_toMatrix_of_mul_eq_one (R := ZMod p) hcert
  rw [toMatrix_ofFn_table p t hq pts (fun i ↦ i) (InverseCertificate.pivot cert)] at h
  exact exists_rank_eq_of_isUnit hinj ht _ _ h

/-- A configuration whose first-jet matrix has a square submatrix of size `t` with all the
monomial columns, certified invertible modulo the prime `p` by `cert` applied to its transpose,
attains the maximal rank `t`. -/
theorem exists_rank_eq_of_cert_cols {q r d t : ℕ} (hq : 0 < q) (pts : List (List ℕ))
    (cert : List ℕ × List ℕ) (hinj : Function.Injective (points q r pts))
    (ht : min ((d + r).choose r) (q * (r + 1)) = t)
    (hcert : PackedMatrix.ofFn p t (InverseCertificate.inverse p cert) *
      PackedMatrix.ofFn p t (fun i k ↦ table q r d hq pts (InverseCertificate.pivot cert k) i) =
        1) :
    ∃ P : Fin q → Fin r → K, Function.Injective P ∧ (firstJetMatrix P d).rank = t := by
  have h := PackedMatrix.isUnit_toMatrix_of_mul_eq_one (R := ZMod p) hcert
  rw [PackedMatrix.toMatrix_ofFn_swap
      (fun k i ↦ table q r d hq pts (InverseCertificate.pivot cert k) i),
    toMatrix_ofFn_table p t hq pts (InverseCertificate.pivot cert) (fun i ↦ i),
    Matrix.isUnit_transpose] at h
  exact exists_rank_eq_of_isUnit hinj ht _ _ h

/-- A certificate modulo the prime `p` for a square submatrix of the first-jet matrix in degree
`d`, with the columns `cols i` at monomials of degree exactly `d` and as many rows as there are such
monomials, kills the forms of degree `d`: over every field of characteristic zero, a form of degree
`d` whose first-jet entries at the certified rows vanish is zero. The rows are read through `rows`,
so that the certificate only selects among the rows that `rows` lists. -/
theorem eq_zero_of_cert {q n d t : ℕ} (ht : t = n.multichoose d) (hq : 0 < q)
    (pts : List (List ℕ)) (rows cols : ℕ → ℕ) (cert : List ℕ × List ℕ)
    (hcols : ∀ k < t, ∑ j, expOf n d (cols k) j = d)
    (hcert : PackedMatrix.ofFn p t (InverseCertificate.inverse p cert) *
      PackedMatrix.ofFn p t (fun i k ↦
        table q n d hq pts (rows (InverseCertificate.pivot cert k)) (cols i)) = 1)
    {f : MvPolynomial.restrictTotalDegree (Fin n) K d}
    (hf : (f : MvPolynomial (Fin n) K).IsHomogeneous d)
    (hjet : ∀ k < t, firstJetMap (fun i j ↦ (points q n pts i j : K)) d f
      (rowOf q n hq (rows (InverseCertificate.pivot cert k))).1
      (rowOf q n hq (rows (InverseCertificate.pivot cert k))).2 = 0) :
    f = 0 := by
  have h := PackedMatrix.isUnit_toMatrix_of_mul_eq_one (R := ZMod p) hcert
  rw [PackedMatrix.toMatrix_ofFn_swap
      (fun k i ↦ table q n d hq pts (rows (InverseCertificate.pivot cert k)) (cols i)),
    toMatrix_ofFn_table p t hq pts (fun k ↦ rows (InverseCertificate.pivot cert k)) cols,
    Matrix.isUnit_transpose] at h
  exact eq_zero_of_isUnit_submatrix_firstJetMatrix (points q n pts)
    (by rw [Fintype.card_fin, ht]) _ _ (fun k ↦ degree_expCol (hcols k k.isLt)) h hf
    fun k ↦ hjet k k.isLt

end Rank

end JetCertificate

end TauCeti
