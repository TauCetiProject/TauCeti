/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.ClosedFamily.Basic
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Scaling
import Mathlib.Order.SuccPred.Int
import TauCeti.Algebra.Order.SuccPred.WithBot
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Dominant
import TauCeti.RepresentationTheory.Crystal.Kashiwara.Tensor.String

/-!
# Similarity maps of closed families of crystals

Let `(B_λ, b_λ)` and `(B'_λ, b'_λ)` be closed families of crystals over a Cartan datum with finite
index set (`TauCeti.KashiwaraCrystal.IsClosedFamily`), and let `m : ℕ`. For every dominant `λ` there
is exactly one scaling map `S : B_λ → B'_(mλ)` of factor `m` with `S b_λ = b'_(mλ)`
(`TauCeti.KashiwaraCrystal.IsClosedFamily.existsUnique_isScaling`). It carries
`f_(iₙ) ⋯ f_(i₁) b_λ` to `f_(iₙ)ᵐ ⋯ f_(i₁)ᵐ b'_(mλ)`. For one family this is Kashiwara's similarity
map `S_m : B(λ) → B(mλ)`.

## The proof

Kashiwara obtains `S_m` from the embeddings of `B(∞)`. We argue instead with the axioms of a closed
family, which are due to Joseph. For `m = 1` the theorem says that lowering words agree on `b_λ` as
they do on `b'_λ`, which is the main step of Joseph's uniqueness theorem for closed families
(*Quantum groups and their primitive ideals*, §6.4), and the induction below generalizes the
argument for that theorem to arbitrary `m`. The theorem itself is derived in
`TauCeti/RepresentationTheory/Crystal/Kashiwara/ClosedFamily/Uniqueness.lean`. Joseph passes to the
limit crystal `B(∞)` of the family, which is not used here.

The induction is on the length of a word `w` defined on `b_λ`. Let `k` be its first letter. If `w`
is a power of `k`, everything is explicit. Otherwise let `j ≠ k` be a letter of `w`, and choose a
dominant `μ` with `⟨μ, hₖ⟩ = 0` and `⟨μ, hⱼ⟩ > 0`. Closedness for `(λ, μ)` and `(μ, λ)` moves
`f_w b_λ` to an element `p ⊗ q` reached from `b_μ ⊗ b_λ`. The first letter `k` acts on `b_λ`, and
some letter up to the first `j` acts on `b_μ`, so `p` and `q` are both reached by shorter words. By
induction they scale, and the tensor product rule is compatible with scaling. Closedness of the
second family leads back to `b'_(mλ)`.

## Main results

* `TauCeti.KashiwaraCrystal.IsClosedFamily.existsUnique_isScaling`: existence and uniqueness of the
  similarity maps.

## References

* A. Joseph, *Quantum groups and their primitive ideals*, Ergebnisse der Mathematik (3) 29,
  Springer, 1995, §6.4.
* M. Kashiwara, *Similarity of crystal bases*, in Lie algebras and their representations (Seoul,
  1995), Contemp. Math. 194, Amer. Math. Soc. (1996), 177–186.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}

namespace IsClosedFamily

/-! ### Elements that scale -/

section ScalesTo

variable {B₁ B₂ B₃ B₄ : Type*} {c₁ : KashiwaraCrystal D B₁} {c₂ : KashiwaraCrystal D B₂}
  {c₃ : KashiwaraCrystal D B₃} {c₄ : KashiwaraCrystal D B₄} {m : ℕ} {i : ι}

/-- The weight and the string functions `εᵢ` of `x'` are `m` times those of `x`. -/
private structure ScalesTo (m : ℕ) (c₁ : KashiwaraCrystal D B₁) (c₂ : KashiwaraCrystal D B₂)
    (x : B₁) (x' : B₂) : Prop where
  wt_eq : c₂.wt x' = m • c₁.wt x
  ε_eq (i : ι) : c₂.ε i x' = m • c₁.ε i x

/-- If `x'` scales `x` and `fᵢ x` is defined, then so is `fᵢᵐ x'`. -/
private theorem ScalesTo.exists_iterate_f {x y : B₁} {x' : B₂} (h : ScalesTo m c₁ c₂ x x')
    (hc₁ : c₁.IsSeminormal) (hc₂ : c₂.IsSeminormal) (hy : c₁.f i x = some y) :
    ∃ y', Option.iterate (c₂.f i) m x' = some y' := by
  rw [← Option.isSome_iff_exists, hc₂.isSome_iterate_f_iff]
  have h0 : 0 < c₁.φ i x := (hc₁.zero_le_φ i x).lt_of_ne fun h0 => by
    simp [(hc₁.f_eq_none_iff i x).2 h0.symm] at hy
  rw [φ_eq_nsmul h.wt_eq (h.ε_eq i)]
  simpa using WithBot.nsmul_add_natCast_le_nsmul_of_lt h0 m

/-- If `x'` scales `x` and `y'` scales `y`, then `x' ⊗ y'` scales `x ⊗ y`. -/
private theorem ScalesTo.tensor {x : B₁} {x' : B₂} {y : B₃} {y' : B₄}
    (hx : ScalesTo m c₁ c₂ x x') (hy : ScalesTo m c₃ c₄ y y') :
    ScalesTo m (c₁.tensor c₃) (c₂.tensor c₄) (x, y) (x', y') where
  wt_eq := by simp [hx.wt_eq, hy.wt_eq]
  ε_eq i := tensor_ε_eq_nsmul hx.wt_eq (hx.ε_eq i) (hy.ε_eq i)

/-- One more letter at the end of a word in which every letter is repeated `m` times. -/
private theorem fWord_flatMap_append_singleton {w : List ι} {x y z : B₁}
    (h : c₁.fWord (w.flatMap (List.replicate m)) x = some y)
    (h' : Option.iterate (c₁.f i) m y = some z) :
    c₁.fWord ((w ++ [i]).flatMap (List.replicate m)) x = some z := by
  rw [List.flatMap_append, fWord_append, h, Option.bind_some, List.flatMap_singleton,
    fWord_replicate, h']

end ScalesTo

variable {B B' : D.dominantWeights → Type*} {c : ∀ lam, KashiwaraCrystal D (B lam)}
  {b : ∀ lam, B lam} {c' : ∀ lam, KashiwaraCrystal D (B' lam)} {b' : ∀ lam, B' lam}

/-! ### The induction -/

/-- The inductive statement: for a word `w` of length at most `n` with `f_w b_λ = x` there is an
element `x'` that scales `x`, and every word `v` with `f_v b_λ = x` leads to `x'` from `b'_(mλ)` if
each of its letters is repeated `m` times. -/
private def Scales (m : ℕ) (c : ∀ lam, KashiwaraCrystal D (B lam)) (b : ∀ lam, B lam)
    (c' : ∀ lam, KashiwaraCrystal D (B' lam)) (b' : ∀ lam, B' lam) (n : ℕ) : Prop :=
  ∀ (lam : D.dominantWeights) (w : List ι) (x : B lam), w.length ≤ n →
    (c lam).fWord w (b lam) = some x →
    ∃ x', ScalesTo m (c lam) (c' (m • lam)) x x' ∧ ∀ v, (c lam).fWord v (b lam) = some x →
      (c' (m • lam)).fWord (v.flatMap (List.replicate m)) (b' (m • lam)) = some x'

section Induction

variable (hc : IsClosedFamily c b) (hc' : IsClosedFamily c' b') {m n : ℕ}
  {lam mu : D.dominantWeights}
include hc hc'

/-- The weight along a word with every letter repeated `m` times. -/
private theorem wt_eq_nsmul {w : List ι} {x : B lam} {x' : B' (m • lam)}
    (hx : (c lam).fWord w (b lam) = some x)
    (hx' : (c' (m • lam)).fWord (w.flatMap (List.replicate m)) (b' (m • lam)) = some x') :
    (c' (m • lam)).wt x' = m • (c lam).wt x := by
  have h : ((w.flatMap (List.replicate m)).map D.root).sum = m • (w.map D.root).sum := by
    simp [List.flatMap_def, List.map_flatten, List.sum_flatten, List.smul_sum, Function.comp_def]
  rw [wt_of_fWord_eq_some hx, wt_of_fWord_eq_some hx', hc.wt_apply, hc'.wt_apply, h, smul_sub,
    AddSubmonoidClass.coe_nsmul]

/-- A word of length at most `n + 1` defined on `b_λ` is defined on `b'_(mλ)` with every letter
repeated `m` times. -/
private theorem exists_fWord_flatMap (h : Scales m c b c' b' n) {w : List ι}
    (hw : w.length ≤ n + 1) {x : B lam} (hx : (c lam).fWord w (b lam) = some x) :
    ∃ x', (c' (m • lam)).fWord (w.flatMap (List.replicate m)) (b' (m • lam)) = some x' := by
  rcases List.eq_nil_or_concat' w with rfl | ⟨w, i, rfl⟩
  · exact ⟨b' (m • lam), by simp⟩
  rw [List.length_append, List.length_singleton] at hw
  obtain ⟨y, hy, hyx⟩ := (fWord_append_singleton_eq_some_iff _).1 hx
  obtain ⟨y', hs, hv⟩ := h lam w y (by omega) hy
  obtain ⟨x', hx'⟩ := hs.exists_iterate_f (hc.isSeminormal lam) (hc'.isSeminormal _) hyx
  exact ⟨x', fWord_flatMap_append_singleton (hv w hy) hx'⟩

/-- A word of length at most `n + 1` on `b_μ ⊗ b_λ` splits into words on the two factors, in the
same way in the second family with every letter repeated `m` times. -/
private theorem exists_fWord_tensor (h : Scales m c b c' b' n) {w : List ι}
    (hw : w.length ≤ n + 1) {p : B mu} {q : B lam}
    (hpq : ((c mu).tensor (c lam)).fWord w (b mu, b lam) = some (p, q)) :
    ∃ (u v : List ι) (p' : B' (m • mu)) (q' : B' (m • lam)), u.length + v.length = w.length ∧
      (c mu).fWord u (b mu) = some p ∧ (c lam).fWord v (b lam) = some q ∧
      (c' (m • mu)).fWord (u.flatMap (List.replicate m)) (b' (m • mu)) = some p' ∧
      (c' (m • lam)).fWord (v.flatMap (List.replicate m)) (b' (m • lam)) = some q' ∧
      ((c' (m • mu)).tensor (c' (m • lam))).fWord (w.flatMap (List.replicate m))
        (b' (m • mu), b' (m • lam)) = some (p', q') := by
  induction w using List.reverseRecOn generalizing p q with
  | nil =>
    obtain ⟨rfl, rfl⟩ : b mu = p ∧ b lam = q := by simpa using hpq
    exact ⟨[], [], b' (m • mu), b' (m • lam), by simp⟩
  | append_singleton w i ih =>
    rw [List.length_append, List.length_singleton] at hw
    obtain ⟨⟨p₀, q₀⟩, h₀, hpq⟩ := (fWord_append_singleton_eq_some_iff _).1 hpq
    obtain ⟨u, v, p', q', hlen, hp, hq, hp', hq', hpq'⟩ := ih (by omega) h₀
    obtain ⟨p'', hsp, hpu⟩ := h mu u p₀ (by omega) hp
    obtain rfl : p'' = p' := Option.some_injective _ ((hpu u hp).symm.trans hp')
    obtain ⟨q'', hsq, hqv⟩ := h lam v q₀ (by omega) hq
    obtain rfl : q'' = q' := Option.some_injective _ ((hqv v hq).symm.trans hq')
    rcases lt_or_ge ((c lam).ε i q₀) ((c mu).φ i p₀) with hlt | hle
    · rw [tensor_f_of_lt hlt, Option.map_eq_some_iff] at hpq
      obtain ⟨p₁, hp₁, heq⟩ := hpq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨p₁', hp₁'⟩ := hsp.exists_iterate_f (hc.isSeminormal mu) (hc'.isSeminormal _) hp₁
      refine ⟨u ++ [i], v, p₁', q'', by simp; omega,
        (fWord_append_singleton_eq_some_iff _).2 ⟨p₀, hp, hp₁⟩, hq,
        fWord_flatMap_append_singleton hp' hp₁', hq', fWord_flatMap_append_singleton hpq' ?_⟩
      rw [iterate_tensor_f_left (by
        rw [hsq.ε_eq, φ_eq_nsmul hsp.wt_eq (hsp.ε_eq i)]
        exact WithBot.nsmul_add_natCast_le_nsmul_of_lt hlt m), hp₁', Option.map_some]
    · rw [tensor_f_of_le hle, Option.map_eq_some_iff] at hpq
      obtain ⟨q₁, hq₁, heq⟩ := hpq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨q₁', hq₁'⟩ := hsq.exists_iterate_f (hc.isSeminormal lam) (hc'.isSeminormal _) hq₁
      refine ⟨u, v ++ [i], p'', q₁', by simp; omega, hp,
        (fWord_append_singleton_eq_some_iff _).2 ⟨q₀, hq, hq₁⟩, hp',
        fWord_flatMap_append_singleton hq' hq₁', fWord_flatMap_append_singleton hpq' ?_⟩
      rw [iterate_tensor_f_right (by
        rw [hsq.ε_eq, φ_eq_nsmul hsp.wt_eq (hsp.ε_eq i)]
        exact nsmul_le_nsmul_right hle m), hq₁', Option.map_some]

/-- Scaling for a value `p ⊗ q` of words of length `n + 1` on `b_μ ⊗ b_λ` with `p ≠ b_μ` and
`q ≠ b_λ`: both factors have depth at most `n`. -/
private theorem exists_scalesTo_tensor (h : Scales m c b c' b' n) {w : List ι}
    (hw : w.length = n + 1) {p : B mu} {q : B lam}
    (hpq : ((c mu).tensor (c lam)).fWord w (b mu, b lam) = some (p, q))
    (hp : p ≠ b mu) (hq : q ≠ b lam) :
    ∃ z', ScalesTo m ((c mu).tensor (c lam)) ((c' (m • mu)).tensor (c' (m • lam))) (p, q) z' ∧
      ∀ v, v.length = n + 1 → ((c mu).tensor (c lam)).fWord v (b mu, b lam) = some (p, q) →
        ((c' (m • mu)).tensor (c' (m • lam))).fWord (v.flatMap (List.replicate m))
          (b' (m • mu), b' (m • lam)) = some z' := by
  obtain ⟨u, v, -, -, hlen, hu, hv, -⟩ := exists_fWord_tensor hc hc' h hw.le hpq
  have hu0 := List.length_pos_iff.2 (show u ≠ [] by rintro rfl; exact hp (by simpa using hu.symm))
  have hv0 := List.length_pos_iff.2 (show v ≠ [] by rintro rfl; exact hq (by simpa using hv.symm))
  obtain ⟨p', hsp, hpu⟩ := h mu u p (by omega) hu
  obtain ⟨q', hsq, hqv⟩ := h lam v q (by omega) hv
  refine ⟨(p', q'), hsp.tensor hsq, fun w' hw' hpq' => ?_⟩
  obtain ⟨u₁, v₁, p₁, q₁, -, hu₁, hv₁, hp₁, hq₁, hT⟩ := exists_fWord_tensor hc hc' h hw'.le hpq'
  rw [hT, Option.some_injective _ (hp₁.symm.trans (hpu u₁ hu₁)),
    Option.some_injective _ (hq₁.symm.trans (hqv v₁ hv₁))]

omit hc' in
/-- If a word `w` acts on `b_μ ⊗ b_λ` through the right factor only, then it is defined on `b_λ`
with the same value, and it does not contain a letter `j` with `⟨μ, hⱼ⟩ > 0`. Indeed the first such
letter would act on `b_μ`. -/
private theorem fWord_eq_some_and_notMem_of_fWord_tensor_eq_some {j : ι}
    (hj : 0 < D.coweight (mu : X) j) {w : List ι} {q : B lam}
    (h : ((c mu).tensor (c lam)).fWord w (b mu, b lam) = some (b mu, q)) :
    (c lam).fWord w (b lam) = some q ∧ j ∉ w := by
  induction w using List.reverseRecOn generalizing q with
  | nil => simpa using h
  | append_singleton w i ih =>
    obtain ⟨⟨p₀, q₀⟩, h₀, h⟩ := (fWord_append_singleton_eq_some_iff _).1 h
    rcases lt_or_ge ((c lam).ε i q₀) ((c mu).φ i p₀) with hlt | hle
    · rw [tensor_f_of_lt hlt, Option.map_eq_some_iff] at h
      obtain ⟨p₁, hp₁, heq⟩ := h
      rw [(Prod.mk.inj heq).1, f_eq_some_iff, hc.e_eq_none] at hp₁
      exact absurd hp₁.symm (Option.some_ne_none _)
    · rw [tensor_f_of_le hle, Option.map_eq_some_iff] at h
      obtain ⟨q₁, hq₁, heq⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨hw, hjw⟩ := ih h₀
      refine ⟨(fWord_append_singleton_eq_some_iff _).2 ⟨q₀, hw, hq₁⟩, ?_⟩
      rw [List.mem_append, List.mem_singleton, not_or]
      refine ⟨hjw, ?_⟩
      rintro rfl
      rw [hc.φ_eq_coweight, (hc.isSeminormal lam).isUpperSeminormal.ε_eq_zero_of_fWord_eq_some
        (hc.exists_fWord_eq_some lam) hjw hw] at hle
      exact hj.not_ge (by exact_mod_cast hle)

/-- Scaling for `f_kʳ b_λ`. -/
private theorem scalesTo_of_replicate {k : ι} {r : ℕ} {x : B lam} {x' : B' (m • lam)}
    (hx : (c lam).fWord (List.replicate r k) (b lam) = some x)
    (hx' : (c' (m • lam)).fWord ((List.replicate r k).flatMap (List.replicate m)) (b' (m • lam)) =
      some x') : ScalesTo m (c lam) (c' (m • lam)) x x' := by
  refine ⟨wt_eq_nsmul hc hc' hx hx', fun i => ?_⟩
  rw [List.flatMap_replicate, List.flatten_replicate_replicate] at hx'
  rcases eq_or_ne i k with rfl | hik
  · rw [fWord_replicate] at hx hx'
    rw [(c lam).ε_of_iterate_f_eq_some hx, (c' (m • lam)).ε_of_iterate_f_eq_some hx',
      hc.ε_eq_zero, hc'.ε_eq_zero, zero_add, zero_add, ← nsmul_one, mul_nsmul, nsmul_one]
  · have hi (n : ℕ) : i ∉ List.replicate n k := fun h => hik (List.eq_of_mem_replicate h)
    rw [(hc.isSeminormal _).isUpperSeminormal.ε_eq_zero_of_fWord_eq_some
        (hc.exists_fWord_eq_some _) (hi _) hx,
      (hc'.isSeminormal _).isUpperSeminormal.ε_eq_zero_of_fWord_eq_some
        (hc'.exists_fWord_eq_some _) (hi _) hx',
      smul_zero]

/-- The main case of the induction: a word `w = k w₀` of length `n + 1` with a letter
`j ≠ k`. -/
private theorem exists_scalesTo_of_ne [Finite ι] (h : Scales m c b c' b' n) {k j : ι}
    {w₀ : List ι} (hjk : j ≠ k) (hjw : j ∈ k :: w₀) (hw : (k :: w₀).length = n + 1)
    {x : B lam} (hx : (c lam).fWord (k :: w₀) (b lam) = some x) :
    ∃ x', ScalesTo m (c lam) (c' (m • lam)) x x' ∧ ∀ v, (c lam).fWord v (b lam) = some x →
      (c' (m • lam)).fWord (v.flatMap (List.replicate m)) (b' (m • lam)) = some x' := by
  obtain ⟨mu, hmu, hj, hmu0⟩ := D.exists_mem_dominantWeights_le_coweight j 1
  lift mu to D.dominantWeights using hmu
  have hk := hmu0 k hjk.symm
  -- Move to `b_μ ⊗ b_λ` and scale there.
  have hx₀ := hc.fWord_tensor_of_fWord_eq_some (mu := mu) hx
  obtain ⟨⟨p, q⟩, hpq⟩ := Option.isSome_iff_exists.1
    ((hc.isSome_fWord_tensor_comm lam mu _).1 (by rw [hx₀, Option.isSome_some]))
  have hp : p ≠ b mu := by
    rintro rfl
    exact (hc.fWord_eq_some_and_notMem_of_fWord_tensor_eq_some (by exact_mod_cast hj) hpq).2 hjw
  have hq : q ≠ b lam := snd_ne_of_fWord_cons_tensor_eq_some
    (by rw [hc.φ_eq_coweight, hk, hc.ε_eq_zero, WithBot.coe_zero]) hpq
  obtain ⟨z', hz', hzv⟩ := exists_scalesTo_tensor hc hc' h hw hpq hp hq
  -- Come back in the second family.
  obtain ⟨x', hx'⟩ := exists_fWord_flatMap hc hc' h hw.le hx
  have hx₀' := hc'.fWord_tensor_of_fWord_eq_some (mu := m • mu) hx'
  refine ⟨x', ⟨wt_eq_nsmul hc hc' hx hx', fun i => ?_⟩, fun v hv => ?_⟩
  · rw [← hc'.tensor_ε_eq_of_fWord_eq_some (hzv _ hw hpq) hx', hz'.ε_eq,
      hc.tensor_ε_eq_of_fWord_eq_some hpq hx]
  · have hvn := (length_eq_of_fWord_eq_some hv hx).trans hw
    obtain ⟨x'', hx''⟩ := exists_fWord_flatMap hc hc' h hvn.le hv
    have hvpq := ((hc.fWord_tensor_eq_comm lam mu _ _).1
      ((hc.fWord_tensor_of_fWord_eq_some hv).trans hx₀.symm)).trans hpq
    have hT := (hc'.fWord_tensor_eq_comm (m • lam) (m • mu) _ _).2
      ((hzv v hvn hvpq).trans (hzv _ hw hpq).symm)
    rw [hc'.fWord_tensor_of_fWord_eq_some hx'', hx₀'] at hT
    rw [hx'', (Prod.mk.inj (Option.some_injective _ hT)).1]

/-- The inductive statement holds for every length. -/
private theorem scales [Finite ι] (m n : ℕ) : Scales m c b c' b' n := by
  induction n with
  | zero =>
    intro lam w x hw hx
    obtain rfl : w = [] := List.length_eq_zero_iff.1 (by omega)
    obtain rfl : b lam = x := by simpa using hx
    refine ⟨b' (m • lam), ⟨by simp [hc.wt_apply, hc'.wt_apply],
      fun i => by rw [hc.ε_eq_zero, hc'.ε_eq_zero, smul_zero]⟩, fun v hv => ?_⟩
    obtain rfl : v = [] := List.length_eq_zero_iff.1 (length_eq_of_fWord_eq_some hv hx)
    simp
  | succ n h =>
    intro lam w x hw hx
    rcases hw.lt_or_eq with hw | hw
    · exact h lam w x (by omega) hx
    obtain ⟨k, w₀, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
    by_cases hk : ∀ j ∈ k :: w₀, j = k
    · rw [List.eq_replicate_of_mem hk] at hx
      obtain ⟨x', hx'⟩ := exists_fWord_flatMap hc hc' h (by simpa using hw.le) hx
      refine ⟨x', scalesTo_of_replicate hc hc' hx hx', fun v hv => ?_⟩
      rwa [List.perm_replicate.1 (perm_of_fWord_eq_some hv hx)]
    · push Not at hk
      obtain ⟨j, hjw, hjk⟩ := hk
      exact exists_scalesTo_of_ne hc hc' h hjk hjw hw hx

end Induction

/-! ### The similarity maps -/

/-- **Similarity maps of closed families**: for closed families `(B_λ, b_λ)` and `(B'_λ, b'_λ)` over
a Cartan datum with finite index set, every `m : ℕ` and every dominant `λ`, there is exactly one
scaling map `B_λ → B'_(mλ)` of factor `m` that carries `b_λ` to `b'_(mλ)`. -/
theorem existsUnique_isScaling [Finite ι] (hc : IsClosedFamily c b) (hc' : IsClosedFamily c' b')
    (m : ℕ) (lam : D.dominantWeights) :
    ∃! S : B lam → B' (m • lam), IsScaling m (c lam) (c' (m • lam)) S ∧
      S (b lam) = b' (m • lam) := by
  choose W hW using hc.exists_fWord_eq_some lam
  choose S hS hv using fun x => scales hc hc' m (W x).length lam (W x) x le_rfl (hW x)
  have hSc : IsScaling m (c lam) (c' (m • lam)) S := by
    refine ⟨fun x => (hS x).wt_eq, fun i x => (hS x).ε_eq i, fun {i x y} h => ?_⟩
    have h' := hv y (W x ++ [i]) ((fWord_append_singleton_eq_some_iff _).2 ⟨x, hW x, h⟩)
    rwa [List.flatMap_append, fWord_append, hv x _ (hW x), Option.bind_some,
      List.flatMap_singleton, fWord_replicate] at h'
  have hSb : S (b lam) = b' (m • lam) := by simpa using (hv (b lam) [] (by simp)).symm
  exact ⟨S, ⟨hSc, hSb⟩, fun T hT => hT.1.eq_of_apply_eq_of_forall_exists_fWord_eq_some hSc
    (hT.2.trans hSb.symm) (hc.exists_fWord_eq_some lam)⟩

end IsClosedFamily

end KashiwaraCrystal

end TauCeti
