import NatCertificate

private theorem witnessPoints :
    intSortedPoints (38 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 50981570640 =
      [0, 5587021440, 5587021440, 9311702400, 9311702400, 18623404800, 18623404800, 28400692320, 28400692320, 34918884000, 34918884000, 35384469120, 35384469120, 35850054240, 38177979840, 38177979840, 58198140000, 58198140000, 68441012640, 77752715040, 77752715040] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 38 7 50981570640 = 20020160160 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 38 7 0 20020160160 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 38 7 1 20020160160 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 38 7 2 20020160160 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 38 7 3 20020160160 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 38 7 4 20020160160 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 38 7 5 20020160160 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 38 7 6 20020160160 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 38 7 7 20020160160 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 38 7 8 20020160160 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 38 7 9 20020160160 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 38 7 10 20020160160 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 38 7 11 20020160160 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 38 7 12 20020160160 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 38 7 13 20020160160 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 38 7 14 20020160160 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 38 7 15 20020160160 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 38 7 16 20020160160 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 38 7 17 20020160160 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 38 7 18 20020160160 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 38 7 19 20020160160 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 38 7 20 20020160160 = true := by
  decide +kernel

theorem exactSample_38_7 :
    ramseyMaxGap ((38 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((20020160160 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 38 7 (by decide) 20020160160 50981570640 ?_ witnessGap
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
