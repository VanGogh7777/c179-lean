module

public import C179Recovered.C179.PrimeRotations
public import C179Recovered.C179.SquareSeed
public import C179Recovered.OrderWitness

@[expose] public section
namespace C179
open A62U5.RoundTwo
/-- Prime-class certificates on the 12 underlying (not repeated quartet)
variables are an alternate input to the local irreducible-cell certificates. -/
structure PrimeChart (a : Cell → ℝ) (q : ℕ) where
  B : Type
  K : Type
  [baseField : Field B]
  [field : Field K]
  [alg : Algebra B K]
  [char0 : CharZero B]
  X : Cell → B
  W : Cell → K
  xn : ∀ k, X k ≠ 0
  power : ∀ k, W k ^ q=algebraMap B K (X k)
  phase : B
  primitive : IsPrimitiveRoot phase q
  generates : Algebra.adjoin B (Set.range W)=⊤
  detect : ∀ p : ℕ, p.Prime → p ∣ q → Detects X p
  embed : K →+* ℂ
  evalW : ∀ k, embed (W k)=((Real.exp (a k/q) : ℝ) : ℂ)
def RootInput (a : Cell → ℝ) (q : ℕ) : Prop := Nonempty (RootChart a q) ∨ Nonempty (PrimeChart a q)
theorem rootInput_excludes {a : Cell → ℝ} {q m : ℕ} (cert : RootInput a q)
    (hq : 1<q) (hm : 0<m) (cop : m.Coprime q) (ha : StrictMono a) (h τ : ℝ) :
    ¬ fourRowTrace (fun i => Real.cosh (((m:ℝ)/q)*a i+h)) τ := by
  rcases cert with H | H
  · obtain ⟨D⟩ := H
    exact rootChart_exclusion D hq hm cop ha h τ
  · obtain ⟨D⟩ := H
    let := D.baseField; let := D.field; let := D.alg; let := D.char0
    exact prime_class_no_trace hq hm cop D.X D.W D.xn D.power D.phase D.primitive D.generates
      D.detect D.embed a ha D.evalW h τ
/-- A private simple divisor for each of the twelve cosh²−1 radicands
supplies the square-class test; embeddings and divisors still require actual physical acquisition. -/
noncomputable def seed_from_orders {K : Type} [Field K] [CharZero K] (a : Cell → ℝ)
    (S : Subfield K) (c : Cell → S) (j : Cell → K) (ι : K →+* ℂ)
    (ec : ∀ k, ι (c k)=((Real.cosh (a k) : ℝ) : ℂ)) (ej : ∀ k, ι (j k)=((Real.sinh (a k) : ℝ) : ℂ))
    (nz : ∀ k, c k^2-1 ≠ 0) (gen : Algebra.adjoin S (Set.range j)=⊤)
    (orders : HasOrders (fun k => c k^2-1) nz 1) : SignChart a 1 :=
  signSeed_from_squares a S c j ι ec ej nz gen (private_simple_detects _ nz orders Nat.prime_two)
end C179
#print axioms C179.rootInput_excludes
#print axioms C179.seed_from_orders
