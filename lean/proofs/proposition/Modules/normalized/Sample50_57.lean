import NatCertificate

private theorem witnessPoints :
    intSortedPoints (50 * maximumGapScale : ℕ) 21
      (57 * (maximumGapScale / 10) : ℕ) 83805321600 =
      [0, 0, 12105213120, 12105213120, 19321782480, 19321782480, 33289336080, 33289336080, 34453298880, 34453298880, 43532208720, 43532208720, 46558512000, 64017954000, 64017954000, 67044257280, 67044257280, 94746571920, 94746571920, 109878088320, 109878088320] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 50 57 83805321600 = 27702314640 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 50 57 0 27702314640 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 50 57 1 27702314640 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 50 57 2 27702314640 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 50 57 3 27702314640 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 50 57 4 27702314640 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 50 57 5 27702314640 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 50 57 6 27702314640 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 50 57 7 27702314640 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 50 57 8 27702314640 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 50 57 9 27702314640 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 50 57 10 27702314640 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 50 57 11 27702314640 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 50 57 12 27702314640 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 50 57 13 27702314640 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 50 57 14 27702314640 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 50 57 15 27702314640 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 50 57 16 27702314640 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 50 57 17 27702314640 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 50 57 18 27702314640 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 50 57 19 27702314640 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 50 57 20 27702314640 = true := by
  decide +kernel

theorem exactSample_50_57 :
    ramseyMaxGap ((50 : ℕ) : ℝ) 21 (((57 : ℕ) : ℝ)/10) =
      ((27702314640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 50 57 (by decide) 27702314640 83805321600 ?_ witnessGap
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
