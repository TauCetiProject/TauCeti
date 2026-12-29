/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Derivation
public import TauCeti.RingTheory.DividedPowers.PDFiltration
import TauCeti.RingTheory.Derivation.Ideal

/-!
# The product of an adic filtration and the divided power filtration

Let `I` be an ideal with divided powers in a commutative ring `B`, and let `K` be another ideal.
The product of the `K`-adic filtration and the divided power filtration `I^[k]` is the filtration
`∑ₖ K ^ (i - k) * I^[k]`. For a perfect field `k` of characteristic `p`, Antieau, Krause and
Nikolaus use it with `K = (p)` on the divided power envelope of the ideal `(z ^ n)` of `W(k)[z]`, to
compute the Nygaard filtration on the prismatic cohomology of `k[z]/z ^ n`.

A divided power derivation lowers this filtration by at most one step (Griffiths transversality),
so the filtration extends to divided power de Rham complexes.

## Main definitions

* `DividedPowers.adicPDFiltration`: the filtration `∑ₖ K ^ (i - k) * I^[k]`.

## Main results

* `DividedPowers.adicPDFiltration_mul_le`: the filtration is multiplicative.
* `DividedPowers.IsDPDerivation.apply_mem_pdFiltration_smul_top`,
  `DividedPowers.IsDPDerivation.apply_mem_adicPDFiltration_smul_top`: Griffiths transversality for the
  divided power filtration and for the product filtration.

## References

* P. Berthelot and A. Ogus, *Notes on crystalline cohomology*, Princeton University Press, 1978,
  §§3, 6 and 8.
* Benjamin Antieau, Achim Krause, Thomas Nikolaus, *On the K-theory of ℤ/p^n*, arXiv:2405.04329v1
  (2024), Lemma 2.8.
-/

public section

namespace DividedPowers

section Semiring

variable {B : Type*} [CommSemiring B] {I : Ideal B} (hI : DividedPowers I) (K : Ideal B)

/-- The product `∑ₖ K ^ (i - k) * I^[k]` of the `K`-adic filtration and of the divided power
filtration of `I`. The terms with `k > i` are contained in the term with `k = i`. -/
def adicPDFiltration (i : ℕ) : Ideal B :=
  ⨆ k, K ^ (i - k) * hI.pdFiltration k

/-- The defining supremum of `adicPDFiltration`. -/
theorem adicPDFiltration_def (i : ℕ) :
    hI.adicPDFiltration K i = ⨆ k, K ^ (i - k) * hI.pdFiltration k := (rfl)

variable {K}

/-- An ideal contains `adicPDFiltration` if it contains all products `K ^ (i - k) * I^[k]`. -/
theorem adicPDFiltration_le_iff {i : ℕ} {L : Ideal B} :
    hI.adicPDFiltration K i ≤ L ↔ ∀ k, K ^ (i - k) * hI.pdFiltration k ≤ L :=
  iSup_le_iff

/-- The product `K ^ a * I^[k]` lies in step `i` as soon as `i ≤ a + k`. -/
theorem pow_mul_pdFiltration_le_adicPDFiltration {a k i : ℕ} (h : i ≤ a + k) :
    K ^ a * hI.pdFiltration k ≤ hI.adicPDFiltration K i :=
  (Ideal.mul_mono_left (Ideal.pow_le_pow_right (by omega))).trans
    (le_iSup (fun k ↦ K ^ (i - k) * hI.pdFiltration k) k)

theorem pow_le_adicPDFiltration (i : ℕ) : K ^ i ≤ hI.adicPDFiltration K i := by
  simpa using hI.pow_mul_pdFiltration_le_adicPDFiltration (K := K) (a := i) (k := 0) le_rfl

theorem pdFiltration_le_adicPDFiltration (i : ℕ) :
    hI.pdFiltration i ≤ hI.adicPDFiltration K i := by
  simpa using hI.pow_mul_pdFiltration_le_adicPDFiltration (K := K) (a := 0) (k := i) (by omega)

@[simp]
theorem adicPDFiltration_zero : hI.adicPDFiltration K 0 = ⊤ :=
  top_le_iff.1 <| by simpa using hI.pow_le_adicPDFiltration (K := K) 0

/-- The product filtration is decreasing. -/
theorem adicPDFiltration_antitone : Antitone (hI.adicPDFiltration K) := fun _ _ hij ↦
  hI.adicPDFiltration_le_iff.2 fun _ ↦ hI.pow_mul_pdFiltration_le_adicPDFiltration (by omega)

/-- The product filtration is multiplicative. -/
theorem adicPDFiltration_mul_le (i j : ℕ) :
    hI.adicPDFiltration K i * hI.adicPDFiltration K j ≤ hI.adicPDFiltration K (i + j) := by
  rw [adicPDFiltration_def _ _ i, adicPDFiltration_def _ _ j, Ideal.iSup_mul]
  refine iSup_le fun k ↦ Ideal.mul_iSup _ _ |>.trans_le <| iSup_le fun l ↦ ?_
  rw [mul_mul_mul_comm, ← pow_add]
  exact (Ideal.mul_mono_right (hI.pdFiltration_mul_le k l)).trans
    (hI.pow_mul_pdFiltration_le_adicPDFiltration (by omega))

end Semiring

section Derivation

variable {A B M : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B] {I : Ideal B}
  {hI : DividedPowers I} [AddCommMonoid M] [Module A M] [Module B M] {θ : Derivation A B M}

private theorem IsDPDerivation.apply_list_prod_mem (hθ : hI.IsDPDerivation θ)
    (l : List (ℕ × B)) (hl : ∀ q ∈ l, q.2 ∈ I) :
    θ (l.map fun q ↦ hI.dpow q.1 q.2).prod ∈
      hI.pdFiltration ((l.map Prod.fst).sum - 1) • (⊤ : Submodule B M) := by
  induction l with
  | nil => simp
  | cons q l ih =>
    have hl' : ∀ r ∈ l, r.2 ∈ I := fun r hr ↦ hl r (List.mem_cons_of_mem _ hr)
    have hq : q.2 ∈ I := hl q List.mem_cons_self
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Derivation.leibniz]
    refine add_mem ?_ ?_
    · refine Submodule.smul_mono_left ((hI.pdFiltration_mul_le q.1
        ((l.map Prod.fst).sum - 1)).trans (hI.pdFiltration_antitone (by omega))) ?_
      rw [Submodule.mul_smul]
      exact Submodule.smul_mem_smul (hI.dpow_mem_pdFiltration hq) (ih hl')
    · obtain ⟨_ | e, x⟩ := q
      · simp [hI.dpow_zero hq]
      · rw [hθ.map_dpow_succ x e, smul_smul]
        exact Submodule.smul_mem_smul (hI.pdFiltration_antitone (by simp; omega)
          (hI.pdFiltration_mul_le _ _ (Ideal.mul_mem_mul
            (hI.list_prod_dpow_mem_pdFiltration l hl' le_rfl)
            (hI.dpow_mem_pdFiltration hq)))) trivial

/-- **Griffiths transversality** for the divided power filtration: a divided power derivation maps
`I^[k + 1]` to `I^[k] • M`. -/
theorem IsDPDerivation.apply_mem_pdFiltration_smul_top (hθ : hI.IsDPDerivation θ) {k : ℕ} {x : B}
    (hx : x ∈ hI.pdFiltration (k + 1)) :
    θ x ∈ hI.pdFiltration k • (⊤ : Submodule B M) := by
  rw [pdFiltration_def, Ideal.span] at hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => exact map_add θ x y ▸ add_mem hx hy
  | mem x hx =>
    obtain ⟨l, hl, hk, rfl⟩ := hx
    exact Submodule.smul_mono_left (hI.pdFiltration_antitone (by omega))
      (hθ.apply_list_prod_mem l hl)
  | smul b x hx ih =>
    rw [smul_eq_mul, Derivation.leibniz]
    refine add_mem (Submodule.smul_mem _ b ih) (Submodule.smul_mem_smul ?_ trivial)
    rw [← Ideal.span, ← pdFiltration_def] at hx
    exact hI.pdFiltration_antitone k.le_succ hx

/-- **Griffiths transversality** for the product of the `K`-adic filtration and the divided power
filtration: a divided power derivation maps step `i + 1` to step `i`. -/
theorem IsDPDerivation.apply_mem_adicPDFiltration_smul_top (hθ : hI.IsDPDerivation θ) {K : Ideal B}
    {i : ℕ} {x : B} (hx : x ∈ hI.adicPDFiltration K (i + 1)) :
    θ x ∈ hI.adicPDFiltration K i • (⊤ : Submodule B M) := by
  rw [adicPDFiltration_def] at hx
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add x y _ _ hx hy => exact map_add θ x y ▸ add_mem hx hy
  | mem k x hx =>
    induction hx using Submodule.mul_induction_on' with
    | add x _ y _ hx hy => exact map_add θ x y ▸ add_mem hx hy
    | mem_mul_mem b hb y hy =>
      rw [Derivation.leibniz]
      refine add_mem ?_ ?_
      · obtain _ | k := k
        · exact Submodule.smul_mem_smul (hI.adicPDFiltration_antitone i.le_succ
            (hI.pow_le_adicPDFiltration _ hb)) trivial
        · refine Submodule.smul_mono_left (hI.pow_mul_pdFiltration_le_adicPDFiltration
            (K := K) (a := i + 1 - (k + 1)) (k := k) (by omega)) ?_
          rw [Submodule.mul_smul]
          exact Submodule.smul_mem_smul hb (hθ.apply_mem_pdFiltration_smul_top hy)
      · obtain hk | hk := Nat.lt_or_ge i k
        · exact Submodule.smul_mem_smul (hI.adicPDFiltration_antitone hk.le
            (hI.pdFiltration_le_adicPDFiltration _ hy)) trivial
        · refine Submodule.smul_mono_left (hI.pow_mul_pdFiltration_le_adicPDFiltration
            (K := K) (a := i - k) (k := k) (by omega)) ?_
          rw [mul_comm, Submodule.mul_smul]
          exact Submodule.smul_mem_smul hy
            (θ.apply_mem_pow_smul_top_of_mem_pow_succ (by rwa [← Nat.sub_add_comm hk]))

end Derivation

end DividedPowers
