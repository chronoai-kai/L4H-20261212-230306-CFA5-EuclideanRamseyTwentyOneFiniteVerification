import NatCertificate

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (90 * (maximumGapScale / 10) : ℕ) 25939742400 =
      [0, 6318655200, 8979141600, 13634992800, 17625722400, 19621087200, 36249127200, 37911931200, 43565464800, 46891072800, 56535336000, 57533018400, 59528383200, 69837768000, 74493619200, 79814592000, 84137882400, 95112388800, 98105436000, 129033590400, 129033590400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 90 25939742400 = 30928154400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 61 90 0 30928154400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 61 90 1 30928154400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 61 90 2 30928154400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 61 90 3 30928154400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 61 90 4 30928154400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 61 90 5 30928154400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 61 90 6 30928154400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 61 90 7 30928154400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 61 90 8 30928154400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 61 90 9 30928154400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 61 90 10 30928154400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 61 90 11 30928154400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 61 90 12 30928154400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 61 90 13 30928154400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 61 90 14 30928154400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 61 90 15 30928154400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 61 90 16 30928154400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 61 90 17 30928154400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 61 90 18 30928154400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 61 90 19 30928154400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 61 90 20 30928154400 = true := by
  decide +kernel

theorem exactSample_61_90 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((90 : ℕ) : ℝ)/10) =
      ((30928154400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 61 90 (by decide) 30928154400 25939742400 ?_ witnessGap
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
