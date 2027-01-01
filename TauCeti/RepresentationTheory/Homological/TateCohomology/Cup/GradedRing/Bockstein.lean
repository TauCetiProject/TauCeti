/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Bockstein
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.GradedRing.Basic
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.LaurentExterior

/-!
# The Bockstein on the Tate cohomology ring

The Bockstein operations `β : Ĥʳ(G, ℤ/n) → Ĥʳ⁺¹(G, ℤ/n)` of a finite group `G` are the components
of an additive endomorphism of the Tate cohomology ring `Ĥ*(G, ℤ/n)`
(`TauCeti.TateCohomology.TateRing.bockstein`). If `G` is cyclic and `n` divides its order,
it is a graded derivation, `β(x y) = β(x) y + (-1)^|x| x β(y)`
(`TauCeti.TateCohomology.TateRing.bockstein_of_mul`). If moreover `n` is odd and equal to the order
of `G`, it is the derivation of `ℤ/n[t, t⁻¹] ⊗ Λ(e)` with `βt = 0` and `βe = 1`.

## Main definitions

* `TauCeti.TateCohomology.TateRing.bockstein`: the Bockstein `β : Ĥ*(G, ℤ/n) → Ĥ*(G, ℤ/n)`.

## Main results

* `TauCeti.TateCohomology.TateRing.bockstein_of_mul`: the Leibniz rule.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), §3.E.
* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018), §IV.1.
-/

public noncomputable section

namespace TauCeti.TateCohomology

/-- **The Bockstein of the Tate cohomology ring** `Ĥ*(G, ℤ/n)`: the additive endomorphism of degree
one whose components are the connecting maps of `0 → ℤ/n → ℤ/n² → ℤ/n → 0`. -/
def TateRing.bockstein (G : Type) [Group G] [Fintype G] (n : ℕ) [NeZero n] :
    TateRing ℤ G (ZMod n) →+ TateRing ℤ G (ZMod n) :=
  DirectSum.toAddMonoid fun r ↦
    (TateRing.of (r + 1)).comp (TateCohomology.bockstein G n r).hom.toAddMonoidHom

/-- On homogeneous classes the Bockstein of the Tate cohomology ring is the connecting map. -/
@[simp]
theorem TateRing.bockstein_of {G : Type} [Group G] [Fintype G] {n : ℕ} [NeZero n] (r : ℤ)
    (x : tateCohomology (Rep.trivial ℤ G (ZMod n)) r) :
    TateRing.bockstein G n (TateRing.of r x) =
      TateRing.of (r + 1) (TateCohomology.bockstein G n r x) :=
  DirectSum.toAddMonoid_of _ _ _

/-- The Leibniz rule for two monomials. -/
private theorem bockstein_of_zmodMonomial_mul {G : Type} [CommGroup G] [Fintype G] {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) {n : ℕ} [NeZero n] (hn : n ∣ Nat.card G) (p q : ℤ) :
    TateRing.bockstein G n (TateRing.of p (zmodMonomial hg hn p) *
        TateRing.of q (zmodMonomial hg hn q)) =
      TateRing.bockstein G n (TateRing.of p (zmodMonomial hg hn p)) *
          TateRing.of q (zmodMonomial hg hn q) +
        p.negOnePow • (TateRing.of p (zmodMonomial hg hn p) *
          TateRing.bockstein G n (TateRing.of q (zmodMonomial hg hn q))) := by
  obtain ⟨c, hc⟩ := exists_bockstein_zmodMonomial_eq_zsmul hg hn
  obtain hp | hp := Int.even_or_odd p <;> obtain hq | hq := Int.even_or_odd q
  · rw [← TateRing.of_cupMul rfl, cupMul_zmodMonomial hg _ (.inl hp)]
    simp [bockstein_zmodMonomial_of_even, hp, hq, hp.add hq]
  · rw [← TateRing.of_cupMul rfl, cupMul_zmodMonomial hg _ (.inl hp), TateRing.bockstein_of,
      TateRing.bockstein_of, TateRing.bockstein_of, hc q hq, hc _ (hp.add_odd hq),
      bockstein_zmodMonomial_of_even hg _ hp, map_zero, zero_mul, zero_add, Int.negOnePow_even _ hp,
      one_smul, map_zsmul, map_zsmul, mul_smul_comm, ← TateRing.of_cupMul (add_assoc p q 1).symm,
      cupMul_zmodMonomial hg _ (.inl hp)]
  · rw [← TateRing.of_cupMul rfl, cupMul_zmodMonomial hg _ (.inr hq), TateRing.bockstein_of,
      TateRing.bockstein_of, TateRing.bockstein_of, hc p hp, hc _ (hp.add_even hq),
      bockstein_zmodMonomial_of_even hg _ hq, map_zero, mul_zero, smul_zero, add_zero, map_zsmul,
      map_zsmul, smul_mul_assoc, ← TateRing.of_cupMul (add_right_comm p 1 q),
      cupMul_zmodMonomial hg _ (.inr hq)]
  · -- The product has even degree, so its Bockstein vanishes. On the right the two terms cancel.
    obtain ⟨m, hm⟩ := exists_zsmul_zmodMonomial_eq hg hn
      (cupMul (ZMod n) p q (p + q) rfl (zmodMonomial hg hn p) (zmodMonomial hg hn q))
    rw [← TateRing.of_cupMul rfl, ← hm, TateRing.bockstein_of, TateRing.bockstein_of,
      TateRing.bockstein_of, map_zsmul, bockstein_zmodMonomial_of_even hg _ (hp.add_odd hq),
      hc p hp, hc q hq, Int.negOnePow_odd _ hp, map_zsmul, map_zsmul, map_zsmul, smul_mul_assoc,
      mul_smul_comm, ← TateRing.of_cupMul (add_right_comm p 1 q),
      ← TateRing.of_cupMul (add_assoc p q 1).symm,
      cupMul_zmodMonomial hg _ (.inl hp.add_one), cupMul_zmodMonomial hg _ (.inr hq.add_one)]
    simp

/-- **The Leibniz rule for the Bockstein**: on the Tate cohomology ring of a cyclic group with
coefficients in `ℤ/n`, where `n` divides the order, `β(x y) = β(x) y + (-1)^p x β(y)` for `x` of
degree `p`. -/
theorem TateRing.bockstein_of_mul {G : Type} [Group G] [Fintype G] [IsCyclic G] {n : ℕ} [NeZero n]
    (hn : n ∣ Nat.card G) {p : ℤ} (x : tateCohomology (Rep.trivial ℤ G (ZMod n)) p)
    (y : TateRing ℤ G (ZMod n)) :
    TateRing.bockstein G n (TateRing.of p x * y) =
      TateRing.bockstein G n (TateRing.of p x) * y +
        p.negOnePow • (TateRing.of p x * TateRing.bockstein G n y) := by
  let := IsCyclic.commGroup (α := G)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨a, rfl⟩ := exists_zsmul_zmodMonomial_eq hg hn x
  induction y using DirectSum.induction_on with
  | zero => simp
  | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, mul_add, mul_add, smul_add]; abel
  | of q y =>
    obtain ⟨b, rfl⟩ := exists_zsmul_zmodMonomial_eq hg hn y
    have h := congrArg (fun z ↦ a • b • z) (bockstein_of_zmodMonomial_mul hg hn p q)
    simpa only [map_zsmul, smul_mul_assoc, mul_smul_comm, smul_add, smul_comm b a,
      smul_comm (Int.negOnePow p)] using h

end TauCeti.TateCohomology
