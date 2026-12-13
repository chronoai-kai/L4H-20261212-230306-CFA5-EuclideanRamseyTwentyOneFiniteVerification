import NatCertificate

private theorem witnessPoints :
    intSortedPoints (59 * maximumGapScale : ℕ) 21
      (95 * (maximumGapScale / 10) : ℕ) 81244603440 =
      [0, 1396755360, 2327925600, 7914947040, 13501968480, 21882500640, 23744841120, 25141596480, 33987713760, 43299416160, 56335799520, 87064417440, 87064417440, 89857928160, 98238460320, 104756652000, 106618992480, 123380056800, 132226174080, 133157344320, 135019684800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 59 95 81244603440 = 30728617920 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 59 95 0 30728617920 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 59 95 1 30728617920 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 59 95 2 30728617920 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 59 95 3 30728617920 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 59 95 4 30728617920 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 59 95 5 30728617920 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 59 95 6 30728617920 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 59 95 7 30728617920 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 59 95 8 30728617920 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 59 95 9 30728617920 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 59 95 10 30728617920 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 59 95 11 30728617920 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 59 95 12 30728617920 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 59 95 13 30728617920 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 59 95 14 30728617920 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 59 95 15 30728617920 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 59 95 16 30728617920 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 59 95 17 30728617920 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 59 95 18 30728617920 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 59 95 19 30728617920 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 59 95 20 30728617920 = true := by
  decide +kernel

theorem exactSample_59_95 :
    ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((95 : ℕ) : ℝ)/10) =
      ((30728617920 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 59 95 (by decide) 30728617920 81244603440 ?_ witnessGap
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
