/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
public import TauCeti.RingTheory.Prismatic.Transversal
import Mathlib.Algebra.GroupWithZero.Action.Regular
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
import TauCeti.RingTheory.Ideal.Dual
import TauCeti.RingTheory.Ideal.Quotient.Regular
import TauCeti.RingTheory.PicardGroup.Contraction
import TauCeti.RingTheory.PicardGroup.Submodule

/-!
# A transversal prism is complete for the ideals `I_r`

Let `(A, I)` be a transversal prism and `I_r = I · φ(I) A ⋯ φ^(r - 1)(I) A`
(`TauCeti.Prismatic.BKTwist.Ir`). Following Bhatt and Lurie (§2.2), `A` is the inverse limit of
the quotients `A / I_r`, and also of the quotients `A / φ(I_r) A`: the decreasing filtrations
`r ↦ I_r` and `r ↦ φ(I_r) A` of `A` are complete and separated
(`TauCeti.IsCompleteFiltration`). These are the inverse systems along which the Breuil–Kisin twist
`A{1} = lim_r I_r / I_r ^ 2` is built, and, through `φ^* I_r ≃ I⁻¹ I_(r + 1)`, its Frobenius.

These topologies are coarser than the `(p, I)`-adic one: `I_r ⊆ (p, I) ^ r`, but `p` is not
topologically nilpotent for them, as `A / I_r` has no `p`-torsion. The proof combines three facts.

* Modulo `p`, the ideals `I_r` cut out a separated filtration: `⋂_r (I_r + (p)) = (p)`
  (`TauCeti.Prism.IsTransversal.iInf_Ir_sup_span_natCast`). An element `x` of this intersection
  is, modulo `p`, a combination `∑ aᵢ fᵢ(y)` with `aᵢ ∈ I`, `fᵢ : I → A` and `y ∈ I_(r + 1)`
  congruent to `x`; since `I_(r + 1) = I · φ(I_r) A` and `φ(I_r) A ⊆ I_r + (p)`, the `fᵢ(y)` lie in
  the intersection again. So the intersection is `I` times itself modulo `p`, and it vanishes by
  derived Nakayama, because `A / p` is derived `I`-complete. Transversality makes `fᵢ(y)`
  independent of `r` modulo `p`.
* Each `A / I_r` is derived `p`-complete and has no `p`-torsion, so it is `p`-adically separated.
  With the previous item and `p`-regularity, this gives `⋂_r (I_r + (p ^ n)) = (p ^ n)` for all
  `n`, hence separatedness since `A` is `p`-adically separated.
* A sequence that is Cauchy for the `I_r` is `(p, I)`-adically Cauchy and converges since `A` is
  derived `(p, I)`-complete; its limit is a limit for the `I_r` because a power of `(p, I)` lies
  in `I_r + (p ^ n)`, and `A / I_r` is `p`-adically separated.

## Main results

* `TauCeti.Prism.IsTransversal.iInf_Ir_sup_span_natCast`: `⋂_r (I_r + (p)) = (p)`.
* `TauCeti.Prism.IsTransversal.isCompleteFiltration_Ir`: `A = lim_r A / I_r`.
* `TauCeti.Prism.IsTransversal.isLeftRegular_natCast_quotient_map_Ir`: `A / φ(I_r) A` has no
  `p`-torsion.
* `TauCeti.Prism.IsTransversal.isCompleteFiltration_map_Ir`: `A = lim_r A / φ(I_r) A`.

## References

* B. Bhatt and J. Lurie, *Absolute prismatic cohomology*, arXiv:2201.06120, §2.2 and
  Construction 2.2.14.
-/

public section

namespace TauCeti.Prism.IsTransversal

open Ideal DeltaRing Prismatic.BKTwist

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [DeltaRing p B] {P : Prism p B}

/-- If `B ⧸ F` has no `p`-torsion for a finitely generated ideal `F` of a prism `B`, then `F` is
closed for the `p`-adic topology: `⋂_n (F + (p ^ n)) = F`. -/
private theorem mem_of_forall_mem_sup_span_pow (P : Prism p B) {F : Ideal B} (hF : F.FG)
    (hreg : ∀ a, (p : B) * a ∈ F → a ∈ F) {x : B} (hx : ∀ n, x ∈ F ⊔ span {(p : B) ^ n}) :
    x ∈ F := by
  have hc : IsDerivedComplete (span {(p : B)}) B := P.isDerivedComplete.of_le le_sup_left
  have hsmul : IsSMulRegular (B ⧸ F) (p : B) := by
    refine IsSMulRegular.of_right_eq_zero_of_smul fun z hz => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem] at hz
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hreg a hz)
  have hH := (hc.quotient_of_fg hc hF).isHausdorff_span_singleton_of_isSMulRegular hsmul
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine hH.haus _ fun n => ?_
  obtain ⟨f, hf, c, hc', rfl⟩ := Submodule.mem_sup.mp (hx n)
  obtain ⟨c, rfl⟩ := mem_span_singleton'.mp hc'
  rw [SModEq.zero, span_singleton_pow, Submodule.ideal_span_singleton_smul, map_add,
    Ideal.Quotient.eq_zero_iff_mem.mpr hf, zero_add, map_mul, mul_comm,
    ← Ideal.Quotient.algebraMap_eq, ← Algebra.smul_def]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

omit [Fact p.Prime] [DeltaRing p B] in
/-- Let `F` be a family of ideals of `B` with each `B ⧸ F r` free of `p`-torsion and
`⋂_r (F r + (p)) = (p)`. Then `⋂_r (F r + (p ^ n)) = (p ^ n)` for every `n`. -/
private theorem mem_span_pow_of_forall_mem_sup {F : ℕ → Ideal B}
    (hreg : ∀ r a, (p : B) * a ∈ F r → a ∈ F r)
    (hsep : ∀ x, (∀ r, x ∈ F r ⊔ span {(p : B)}) → x ∈ span {(p : B)}) (n : ℕ) {x : B}
    (hx : ∀ r, x ∈ F r ⊔ span {(p : B) ^ n}) : x ∈ span {(p : B) ^ n} := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    -- `x = c p`, and `p (c - d p ^ n) ∈ F r` whenever `x - d p ^ (n + 1) ∈ F r`.
    obtain ⟨c, rfl⟩ := mem_span_singleton'.mp (hsep x fun r => sup_le_sup_left
      ((span_singleton_le_span_singleton).mpr (dvd_pow_self _ n.succ_ne_zero)) _ (hx r))
    obtain ⟨e, rfl⟩ := mem_span_singleton'.mp (ih fun r => by
      obtain ⟨f, hf, d, hd, hfd⟩ := Submodule.mem_sup.mp (hx r)
      obtain ⟨d, rfl⟩ := mem_span_singleton'.mp hd
      have hcd : c - d * (p : B) ^ n ∈ F r := hreg r _ (by
        convert hf using 1
        linear_combination (-1 : B) * hfd)
      simpa using add_mem (mem_sup_left hcd)
        (mem_sup_right (mul_mem_left _ d (mem_span_singleton_self ((p : B) ^ n)))))
    exact mem_span_singleton'.mpr ⟨e, by ring⟩

/-- A criterion for completeness of a filtration of a prism `(B, I)` with `B` without `p`-torsion,
coarser than the `(p, I)`-adic topology. Let `F` be a decreasing filtration by finitely generated
ideals with `F r ⊆ (p, I) ^ r`, such that `(p, I)` lies in the radical of each `F r + (p)`, each
`B ⧸ F r` has no `p`-torsion and `⋂_r (F r + (p)) = (p)`. Then `F` is complete and separated. -/
private theorem isCompleteFiltration_of (P : Prism p B) (hp : IsLeftRegular (p : B))
    {F : ℕ → Ideal B} (hanti : Antitone F) (hfg : ∀ r, (F r).FG)
    (hle : ∀ r, F r ≤ (span {(p : B)} ⊔ P.ideal) ^ r)
    (hrad : ∀ r, span {(p : B)} ⊔ P.ideal ≤ (F r ⊔ span {(p : B)}).radical)
    (hreg : ∀ r a, (p : B) * a ∈ F r → a ∈ F r)
    (hsep : ∀ x, (∀ r, x ∈ F r ⊔ span {(p : B)}) → x ∈ span {(p : B)}) :
    IsCompleteFiltration F := by
  set J := span {(p : B)} ⊔ P.ideal
  have hJfg : J.FG := (Submodule.fg_span_singleton _).sup (P.fg_ideal)
  -- A power of `(p, I)` lies in `F r + (p ^ n)`.
  have hcof (r n : ℕ) : ∃ s, J ^ s ≤ F r ⊔ span {(p : B) ^ n} := by
    refine exists_pow_le_of_le_radical_of_fg ((hrad r).trans ?_) hJfg
    refine radical_le_radical_iff.mpr (sup_le (le_sup_left.trans le_radical) ?_)
    exact (span_singleton_le_iff_mem _).mpr ⟨n, mem_sup_right (mem_span_singleton_self _)⟩
  have hcl (r : ℕ) {x : B} (hx : ∀ n, x ∈ F r ⊔ span {(p : B) ^ n}) : x ∈ F r :=
    mem_of_forall_mem_sup_span_pow P (hfg r) (hreg r) hx
  refine ⟨hanti, fun x hx => ?_, fun x hx => ?_⟩
  · -- Separatedness: `x ∈ (p ^ n)` for all `n`, and `B` is `p`-adically separated.
    have hc : IsDerivedComplete (span {(p : B)}) B := P.isDerivedComplete.of_le le_sup_left
    have hH := hc.isHausdorff_span_singleton_of_isSMulRegular hp.isSMulRegular
    refine hH.haus x fun n => ?_
    obtain ⟨c, rfl⟩ := mem_span_singleton'.mp
      (mem_span_pow_of_forall_mem_sup hreg hsep n fun r => mem_sup_left (hx r))
    rw [SModEq.zero, span_singleton_pow, Submodule.ideal_span_singleton_smul, mul_comm,
      ← smul_eq_mul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  · -- Completeness: the `(p, I)`-adic limit is a limit for `F`.
    have hdiff (m n : ℕ) (hmn : m ≤ n) : x n - x m ∈ F m := by
      induction n, hmn using Nat.le_induction with
      | base => simp
      | succ n hmn ih => simpa using add_mem (hanti hmn (hx n)) ih
    obtain ⟨L, hL⟩ := (P.isDerivedComplete.isPrecomplete hJfg).prec fun {m n} hmn => by
      rw [SModEq.sub_mem, smul_eq_mul, mul_top, ← neg_sub]
      exact neg_mem (hle m (hdiff m n hmn))
    refine ⟨L, fun r => hcl r fun n => ?_⟩
    obtain ⟨s, hs⟩ := hcof r n
    have hLt := (SModEq.sub_mem.mp (hL (max r s)).symm)
    rw [smul_eq_mul, mul_top] at hLt
    have hsplit : L - x r = (L - x (max r s)) + (x (max r s) - x r) := by ring
    rw [hsplit]
    exact add_mem (hs (Ideal.pow_le_pow_right (le_max_right r s) hLt))
      (mem_sup_left (hdiff r _ (le_max_left r s)))

variable (hP : P.IsTransversal)
include hP

/-- Modulo `p`, the intersection `K = ⋂_r (I_r + (p))` of a transversal prism is `I K`. Write an
element of `K` as `y_r + (p)` with `y_r ∈ I_(r + 1) = I · φ(I_r) B`; for a functional `f` on `I`,
`f(y_r) ∈ φ(I_r) B ⊆ I_r + (p)`, and `f(y_0) ≡ f(y_r)` modulo `p` by transversality. Writing
`1 = ∑ fᵢ(aᵢ)` then gives `y_0 = ∑ aᵢ fᵢ(y_0) ∈ I K`. -/
private theorem iInf_Ir_sup_span_le :
    ⨅ r, (Ir (frobenius p B) P.ideal r ⊔ span {(p : B)}) ≤
      P.ideal * (⨅ r, (Ir (frobenius p B) P.ideal r ⊔ span {(p : B)})) ⊔ span {(p : B)} := by
  intro y hy
  rw [Submodule.mem_iInf] at hy
  choose y' hy' z hz hyz using fun r => Submodule.mem_sup.mp (hy (r + 1))
  have hyI (r : ℕ) : y' r ∈ P.ideal := Ir_le _ _ r.succ_pos (hy' r)
  -- `y' 0 - y' r = p c` with `c ∈ I`, by transversality.
  have hc (r : ℕ) : ∃ c ∈ P.ideal, y' 0 - y' r = p * c := by
    obtain ⟨c₀, hc₀⟩ := mem_span_singleton'.mp (hz 0)
    obtain ⟨c, hc⟩ := mem_span_singleton'.mp (hz r)
    have hdiff : y' 0 - y' r = p * (c - c₀) := by linear_combination hyz 0 - hyz r + hc₀ - hc
    have hreg : IsLeftRegular (Ideal.Quotient.mk P.ideal (p : B)) := by
      rw [map_natCast]
      exact P.isTransversal_iff.mp hP
    exact ⟨c - c₀, Ideal.Quotient.isLeftRegular_mk_iff.mp hreg _
      (hdiff ▸ sub_mem (hyI 0) (hyI r)), hdiff⟩
  -- For a functional `f` on `I`, `f (y' 0)` lies in the intersection.
  have hf (f : Module.Dual B P.ideal) :
      f ⟨y' 0, hyI 0⟩ ∈ ⨅ r, (Ir (frobenius p B) P.ideal r ⊔ span {(p : B)}) := by
    refine Submodule.mem_iInf _ |>.mpr fun r => ?_
    obtain ⟨c, hcI, hcr⟩ := hc r
    have hsplit : (⟨y' 0, hyI 0⟩ : P.ideal) = ⟨y' r, hyI r⟩ + (p : B) • ⟨c, hcI⟩ :=
      Subtype.ext (by
        simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]
        linear_combination hcr)
    rw [hsplit, map_add, map_smul, smul_eq_mul]
    refine add_mem ?_ (mem_sup_right (mul_mem_right _ _ (mem_span_singleton_self _)))
    have hmul : y' r ∈ P.ideal * (Ir (frobenius p B) P.ideal r).map (frobenius p B) :=
      Ir_succ' (frobenius p B) P.ideal r ▸ hy' r
    exact map_le_sup_span_natCast _ (isFrobeniusLift_frobenius p B)
      (P.ideal.apply_mem_of_mem_mul f hmul)
  -- `y' 0 = ∑ aᵢ fᵢ(y' 0)` for `1 = ∑ fᵢ(aᵢ)`.
  obtain ⟨s, hs⟩ := Module.Invertible.exists_finset_sum_apply_eq_one (R := B) (M := P.ideal)
  have hsum : y' 0 = ∑ q ∈ s, (q.2 : B) * q.1 ⟨y' 0, hyI 0⟩ := by
    have h := congrArg Subtype.val (congrArg (· • (⟨y' 0, hyI 0⟩ : P.ideal)) hs)
    simp only [Finset.sum_smul, Module.Invertible.apply_smul_comm _ _ (⟨y' 0, hyI 0⟩ : P.ideal),
      one_smul, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul] at h
    exact h.symm.trans (Finset.sum_congr rfl fun q _ => mul_comm _ _)
  have hmem : ∑ q ∈ s, (q.2 : B) * q.1 ⟨y' 0, hyI 0⟩ ∈
      P.ideal * ⨅ r, (Ir (frobenius p B) P.ideal r ⊔ span {(p : B)}) :=
    sum_mem fun q _ => mul_mem_mul q.2.property (hf q.1)
  rw [← hsum] at hmem
  rw [← hyz 0]
  exact add_mem (mem_sup_left hmem) (mem_sup_right (hz 0))

/-- **`B ⧸ p` is separated for the ideals `I_r`.** For a transversal prism `(B, I)`,
`⋂_r (I_r + (p)) = (p)`. -/
theorem iInf_Ir_sup_span_natCast :
    ⨅ r, (Ir (frobenius p B) P.ideal r ⊔ span {(p : B)}) = span {(p : B)} := by
  set K := ⨅ r, (Ir (frobenius p B) P.ideal r ⊔ span {(p : B)})
  refine le_antisymm (fun x hx => ?_) (le_iInf fun r => le_sup_right)
  -- The image of `K` in `B ⧸ (p)` lies in the kernel of the map to `∏_r B ⧸ (I_r + (p))`, which
  -- is derived `I`-complete and equal to `I` times itself; it vanishes by derived Nakayama.
  let g : (B ⧸ span {(p : B)}) →ₗ[B] ∀ r : ℕ, B ⧸ (Ir (frobenius p B) P.ideal r ⊔ span {(p : B)}) :=
    LinearMap.pi fun r => Submodule.factor le_sup_right
  have hmem (y : B) : Submodule.Quotient.mk y ∈ LinearMap.ker g ↔ y ∈ K := by
    simp [g, K, funext_iff, Submodule.mem_iInf, Ideal.Quotient.eq_zero_iff_mem]
  have hI : IsDerivedComplete P.ideal B := P.isDerivedComplete.of_le le_sup_right
  have hK : IsDerivedComplete P.ideal (LinearMap.ker g) :=
    (hI.quotient_of_fg hI (Submodule.fg_span_singleton _)).ker (IsDerivedComplete.pi fun r =>
      hI.quotient_of_fg hI (Submodule.FG.sup (fg_Ir _ (P.fg_ideal) r)
        (Submodule.fg_span_singleton _))) g
  have hle : LinearMap.ker g ≤ P.ideal • LinearMap.ker g := by
    intro z hz
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
    have h := Submodule.mem_map_of_mem (f := (span {(p : B)}).mkQ)
      (iInf_Ir_sup_span_le hP ((hmem y).mp hz))
    rw [Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq, ← Ideal.smul_eq_mul,
      Submodule.map_smul''] at h
    have hKg : Submodule.map (span {(p : B)}).mkQ K ≤ LinearMap.ker g := by
      rintro _ ⟨y, hy, rfl⟩
      exact (hmem y).mpr hy
    exact Submodule.smul_mono le_rfl hKg h
  have hbot : LinearMap.ker g = ⊥ := by
    have : Subsingleton (LinearMap.ker g) := hK.subsingleton_of_smul_top_eq_top (P.fg_ideal) <|
      Submodule.map_injective_of_injective (LinearMap.ker g).injective_subtype <| by
        rw [Submodule.map_smul'', Submodule.map_subtype_top]
        exact le_antisymm Submodule.smul_le_right hle
    exact Submodule.eq_bot_of_subsingleton
  have hx' := (hmem x).mpr hx
  rwa [hbot, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hx'

/-- **A transversal prism is complete for the ideals `I_r`.** For a transversal prism `(B, I)`,
the filtration `r ↦ I_r` of `B` is complete and separated, so that `B = lim_r B / I_r` (Bhatt and
Lurie, §2.2). -/
theorem isCompleteFiltration_Ir : IsCompleteFiltration (Ir (frobenius p B) P.ideal) := by
  refine isCompleteFiltration_of P hP.isLeftRegular_natCast (Ir_antitone _ _)
    (fg_Ir _ (P.fg_ideal)) (Ir_le_span_sup_pow _ (isFrobeniusLift_frobenius p B))
    (fun r => sup_le (le_sup_right.trans le_radical)
      (le_radical_Ir_sup_span _ (isFrobeniusLift_frobenius p B) r))
    (fun r => Ideal.Quotient.isLeftRegular_mk_iff.mp ?_) fun x hx => ?_
  · rw [map_natCast]
    exact hP.isLeftRegular_natCast_quotient_Ir r
  · rw [← hP.iInf_Ir_sup_span_natCast]
    exact Submodule.mem_iInf _ |>.mpr hx

/-- For a transversal prism `(B, I)`, `B ⧸ φ(I_r) B` has no `p`-torsion. Since
`I · φ(I_r) B = I_(r + 1)` and `B ⧸ I_(r + 1)` has no `p`-torsion, this follows by cancelling the
invertible ideal `I`. -/
theorem isLeftRegular_natCast_quotient_map_Ir (r : ℕ) :
    IsLeftRegular (p : B ⧸ (Ir (frobenius p B) P.ideal r).map (frobenius p B)) := by
  rw [← map_natCast (Ideal.Quotient.mk _)]
  refine Ideal.Quotient.isLeftRegular_mk_iff.mpr fun a ha => ?_
  have hreg := hP.isLeftRegular_natCast_quotient_Ir (r + 1)
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.isLeftRegular_mk_iff,
    Ir_succ'] at hreg
  rw [← mul_colon_eq_of_invertible P.ideal (map (frobenius p B) (Ir (frobenius p B) P.ideal r))]
  refine Submodule.mem_colon.mpr fun b hb => hreg _ ?_
  have hab : (p : B) * (a • b) = b * (p * a) := by rw [smul_eq_mul]; ring
  rw [hab]
  exact mul_mem_mul hb ha

/-- **A transversal prism is complete for the ideals `φ(I_r) B`.** For a transversal prism
`(B, I)`, the filtration `r ↦ φ(I_r) B` of `B` is complete and separated, so that
`B = lim_r B / φ(I_r) B` (Bhatt and Lurie, §2.2). -/
theorem isCompleteFiltration_map_Ir :
    IsCompleteFiltration fun r => (Ir (frobenius p B) P.ideal r).map (frobenius p B) := by
  have hφ := isFrobeniusLift_frobenius p B
  -- `φ` preserves `(p, I)`, and `φ(I_r) B ⊆ I_r + (p)`.
  have hJ : (span {(p : B)} ⊔ P.ideal).map (frobenius p B) ≤ span {(p : B)} ⊔ P.ideal :=
    (map_le_sup_span_natCast _ hφ).trans (sup_le le_rfl le_sup_left)
  have hsub (r : ℕ) : (Ir (frobenius p B) P.ideal r).map (frobenius p B) ≤
      Ir (frobenius p B) P.ideal r ⊔ span {(p : B)} :=
    map_le_sup_span_natCast _ hφ
  refine isCompleteFiltration_of P hP.isLeftRegular_natCast
    (fun _ _ h => map_mono (Ir_antitone _ _ h)) (fun r => (fg_Ir _ (P.fg_ideal) r).map _)
    (fun r => (map_mono (Ir_le_span_sup_pow _ hφ r)).trans ?_) (fun r => ?_)
    (fun r => Ideal.Quotient.isLeftRegular_mk_iff.mp ?_) fun x hx => ?_
  · rw [Ideal.map_pow]
    exact pow_le_pow_left hJ r
  · -- `I_r` lies in the radical of `φ(I_r) B + (p)`, since `u ^ p ≡ φ(u)` modulo `p`.
    refine (sup_le (le_sup_right.trans le_radical) (le_radical_Ir_sup_span _ hφ r)).trans
      (radical_le_radical_iff.mpr (sup_le (fun u hu => ⟨p, ?_⟩) (le_sup_right.trans le_radical)))
    have h := mem_map_of_mem (frobenius p B) hu
    rw [frobenius_apply] at h
    simpa using sub_mem (mem_sup_left h) (mem_sup_right (mul_mem_right _ _
      (mem_span_singleton_self _)) : (p : B) * delta p u ∈ _ ⊔ span {(p : B)})
  · rw [map_natCast]
    exact hP.isLeftRegular_natCast_quotient_map_Ir r
  · rw [← hP.iInf_Ir_sup_span_natCast]
    exact Submodule.mem_iInf _ |>.mpr fun r => sup_le (hsub r) le_sup_right (hx r)

end TauCeti.Prism.IsTransversal
