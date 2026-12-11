-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Quantum.Measurement.LudersSubObservableClosure

open scoped BigOperators ComplexOrder MatrixOrder

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  left
  by_contra noCounterexample
  apply D5.S3.Quantum.Measurement.LudersSubObservableClosure.result
  intro d n K positiveK completeK
  by_contra notSob
  apply noCounterexample
  have hermitianK (x : Fin n) : (K x).conjTranspose = K x :=
    (positiveK x).isHermitian.eq
  refine ⟨d, n, fun _ => 1, fun x _ => K x, ?_, ?_⟩
  · simpa only [Fin.sum_univ_one, hermitianK] using completeK
  · simpa only [Fin.sum_univ_one, hermitianK,
      D5.S3.Quantum.Measurement.LudersSubObservableClosure.IsSobEffectAlgebra,
      D5.S3.Quantum.Measurement.LudersSubObservableClosure.IsSubObservable,
      D5.S3.Quantum.Measurement.LudersSubObservableClosure.ludersImage] using notSob
