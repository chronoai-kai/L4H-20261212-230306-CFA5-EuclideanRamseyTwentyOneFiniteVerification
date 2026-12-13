import NatCertificate

private theorem witnessPoints :
    intSortedPoints (55 * maximumGapScale : ℕ) 21
      (81 * (maximumGapScale / 10) : ℕ) 42434758080 =
      [0, 11273811120, 40705441920, 40705441920, 59195822400, 59362102800, 63319576320, 66744952560, 68407756560, 68806829520, 84636723600, 87097673520, 90855610560, 95777510400, 102728031120, 102927567600, 104424091200, 114234634800, 118192108320, 122714935200, 127437298560] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 55 81 42434758080 = 29431630800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 55 81 0 29431630800 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 55 81 1 29431630800 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 55 81 2 29431630800 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 55 81 3 29431630800 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 55 81 4 29431630800 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 55 81 5 29431630800 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 55 81 6 29431630800 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 55 81 7 29431630800 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 55 81 8 29431630800 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 55 81 9 29431630800 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 55 81 10 29431630800 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 55 81 11 29431630800 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 55 81 12 29431630800 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 55 81 13 29431630800 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 55 81 14 29431630800 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 55 81 15 29431630800 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 55 81 16 29431630800 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 55 81 17 29431630800 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 55 81 18 29431630800 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 55 81 19 29431630800 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 55 81 20 29431630800 = true := by
  decide +kernel

theorem exactSample_55_81 :
    ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((81 : ℕ) : ℝ)/10) =
      ((29431630800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 55 81 (by decide) 29431630800 42434758080 ?_ witnessGap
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
