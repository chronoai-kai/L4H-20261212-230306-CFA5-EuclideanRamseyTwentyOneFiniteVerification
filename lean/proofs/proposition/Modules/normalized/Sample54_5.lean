import NatCertificate

private theorem witnessPoints :
    intSortedPoints (54 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 32385553200 =
      [0, 5751345600, 6572966400, 10818007200, 15199984800, 18075657600, 18075657600, 43545902400, 45599954400, 56281024800, 60389128800, 62580117600, 63812548800, 72302630400, 72713440800, 92158466400, 93390897600, 95855760000, 103250347200, 117080964000, 118724205600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 54 5 32385553200 = 25470244800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 54 5 0 25470244800 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 54 5 1 25470244800 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 54 5 2 25470244800 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 54 5 3 25470244800 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 54 5 4 25470244800 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 54 5 5 25470244800 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 54 5 6 25470244800 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 54 5 7 25470244800 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 54 5 8 25470244800 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 54 5 9 25470244800 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 54 5 10 25470244800 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 54 5 11 25470244800 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 54 5 12 25470244800 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 54 5 13 25470244800 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 54 5 14 25470244800 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 54 5 15 25470244800 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 54 5 16 25470244800 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 54 5 17 25470244800 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 54 5 18 25470244800 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 54 5 19 25470244800 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 54 5 20 25470244800 = true := by
  decide +kernel

theorem exactSample_54_5 :
    ramseyMaxGap ((54 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((25470244800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 54 5 (by decide) 25470244800 32385553200 ?_ witnessGap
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
