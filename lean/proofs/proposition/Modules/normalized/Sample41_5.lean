import NatCertificate

private theorem witnessPoints :
    intSortedPoints (41 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 17625722400 =
      [0, 2327925600, 2660486400, 6318655200, 8480300400, 10475665200, 32092117200, 32092117200, 33422360400, 40904978400, 43232904000, 46392231600, 47057353200, 51380643600, 55537653600, 69172646400, 70835450400, 73662217200, 76655264400, 88128612000, 89126294400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 41 5 17625722400 = 21616452000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 41 5 0 21616452000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 41 5 1 21616452000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 41 5 2 21616452000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 41 5 3 21616452000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 41 5 4 21616452000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 41 5 5 21616452000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 41 5 6 21616452000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 41 5 7 21616452000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 41 5 8 21616452000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 41 5 9 21616452000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 41 5 10 21616452000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 41 5 11 21616452000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 41 5 12 21616452000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 41 5 13 21616452000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 41 5 14 21616452000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 41 5 15 21616452000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 41 5 16 21616452000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 41 5 17 21616452000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 41 5 18 21616452000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 41 5 19 21616452000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 41 5 20 21616452000 = true := by
  decide +kernel

theorem exactSample_41_5 :
    ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((21616452000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 41 5 (by decide) 21616452000 17625722400 ?_ witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
