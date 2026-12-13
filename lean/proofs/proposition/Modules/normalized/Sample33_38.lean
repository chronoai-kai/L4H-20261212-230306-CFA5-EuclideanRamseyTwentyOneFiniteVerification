import NatCertificate

private theorem witnessPoints :
    intSortedPoints (33 * maximumGapScale : ℕ) 21
      (38 * (maximumGapScale / 10) : ℕ) 46491999840 =
      [0, 997682400, 7316337600, 9311702400, 11373579360, 11972188800, 17160137280, 17359673760, 21483427680, 25274620800, 31460251680, 33256080000, 33256080000, 51613436160, 56601848160, 60592577760, 61257699360, 64184234400, 64383770880, 71567084160, 73562448960] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 33 38 46491999840 = 18357356160 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 33 38 0 18357356160 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 33 38 1 18357356160 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 33 38 2 18357356160 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 33 38 3 18357356160 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 33 38 4 18357356160 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 33 38 5 18357356160 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 33 38 6 18357356160 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 33 38 7 18357356160 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 33 38 8 18357356160 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 33 38 9 18357356160 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 33 38 10 18357356160 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 33 38 11 18357356160 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 33 38 12 18357356160 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 33 38 13 18357356160 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 33 38 14 18357356160 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 33 38 15 18357356160 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 33 38 16 18357356160 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 33 38 17 18357356160 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 33 38 18 18357356160 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 33 38 19 18357356160 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 33 38 20 18357356160 = true := by
  decide +kernel

theorem exactSample_33_38 :
    ramseyMaxGap ((33 : ℕ) : ℝ) 21 (((38 : ℕ) : ℝ)/10) =
      ((18357356160 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 33 38 (by decide) 18357356160 46491999840 ?_ witnessGap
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
