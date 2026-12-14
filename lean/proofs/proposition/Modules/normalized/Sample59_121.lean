import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 853572720 (.node 161164080 (.node 125349840 (.node 89535600 (.leaf 77597520) .empty) (.leaf 155195040)) (.node 523783260 (.leaf 232792560) (.leaf 598609440))) (.node 1237476240 (.node 1121636880 (.node 1047566520 (.leaf 897914160) .empty) (.leaf 1163962800)) (.node 1417918320 (.leaf 1293292000) (.leaf 1563035760))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2677114440 (.node 2250328080 (.node 2124232110 (.node 2010481200 (.leaf 1939938000) .empty) (.leaf 2161645200)) (.node 2508986480 (.leaf 2306762640) (.leaf 2560718160))) (.node 3425376240 (.node 3126071520 (.leaf 3026303280) (.leaf 3200897700)) (.node 3599331120 (.leaf 3569485920) (.leaf 3635145360))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1714199760 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4785180400 (.node 4216131920 (.node 3957473520 (.node 3724680960 (.leaf 3670959600) .empty) (.leaf 4090497840)) (.node 4423058640 (.leaf 4277563290) (.leaf 4689107280))) (.node 5819814000 (.node 5354228880 (.leaf 5043838800) (.leaf 5653533600)) (.node 5901976080 (.leaf 5878012140) (.leaf 5923277360))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6750984240 (.node 6518191680 (.node 6340173840 (.node 6246600360 (.leaf 6121074960) .empty) (.leaf 6440594160)) (.node 6617959920 (.leaf 6559272720) (.leaf 6634587960))) (.node 7138971840 (.node 6971524560 (.leaf 6954677730) (.leaf 7061374320)) (.node 7180755120 (.leaf 7144940880) (.leaf 7216569360))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6000874880 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3647083440 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8401695120 (.node 8031343320 (.node 7881690960 (.node 7837349520 (.leaf 7809132240) .empty) (.leaf 7914947040)) (.node 8180995680 (.leaf 8105413680) (.leaf 8354666320))) (.node 9145422000 (.node 8613324720 (.node 8555126580 (.leaf 8466297840) .empty) (.leaf 8923714800)) (.node 9492763280 (.leaf 9311702400) (.leaf 9744031440))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10786055280 (.node 10654736400 (.node 10409153040 (.node 10184674500 (.leaf 10010080080) .empty) (.leaf 10630860240)) (.node 10708457760 (.leaf 10690550640) (.leaf 10726364880))) (.node 11785123350 (.node 11600829240 (.leaf 11406835440) (.leaf 11672884080)) (.node 11924152240 (.leaf 11846554720) (.leaf 12105213120))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9816086280 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13501968480 (.node 12936615120 (.node 12803590800 (.node 12493200720 (.leaf 12338005680) .empty) (.leaf 12861788940)) (.node 13235919840 (.leaf 13062249200) (.leaf 13385572200))) (.node 13981247280 (.node 13631297680 (.leaf 13607783280) (.leaf 13904064720)) (.node 14164531920 (.leaf 14122748640) (.leaf 14200346160))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15464077200 (.node 14792909040 (.node 14496627600 (.node 14419445040 (.leaf 14277943680) .empty) (.leaf 14638543920)) (.node 15015120120 (.leaf 14898723840) (.leaf 15338443120))) (.node 15907491600 (.node 15597101520 (.leaf 15538903380) (.leaf 15695119440)) (.node 16295479200 (.leaf 16062686640) (.leaf 16554137600))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14236160400 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12271493520 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7512850800 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 18216017820 (.node 17710141680 (.node 16993856880 (.node 16799863080 (.leaf 16727808240) .empty) (.leaf 17692234560)) (.node 17769832080 (.leaf 17745955920) (.leaf 17991539280))) (.node 19088989920 (.node 18656660880 (.node 18584606040 (.leaf 18390612240) .empty) (.leaf 18907929040)) (.node 19255270320 (.leaf 19166587440) (.leaf 19292683410))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 20485745280 (.node 20219696640 (.node 19998997200 (.node 19787367600 (.leaf 19702715760) .empty) (.leaf 20046026000)) (.node 20295278640 (.leaf 20252952720) (.leaf 20369349000))) (.node 20887841520 (.node 20563342800 (.leaf 20519001360) (.leaf 20591560080)) (.node 21219937200 (.leaf 21184122960) (.leaf 21255751440))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 19476977520 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 22154091960 (.node 21649708080 (.node 21429167760 (.node 21339318000 (.leaf 21291565680) .empty) (.leaf 21446014590)) (.node 21960098160 (.leaf 21782732400) (.leaf 22060518480))) (.node 22522680180 (.node 22477414960 (.leaf 22279617360) (.leaf 22498716240)) (.node 22717815120 (.leaf 22580878320) (.leaf 22747158720))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 24310194480 (.node 23938834920 (.node 23615511920 (.node 23356853520 (.leaf 23046463440) .empty) (.leaf 23711585040)) (.node 24123129030 (.leaf 23977633680) (.leaf 24184560400))) (.node 24753608880 (.node 24676011360 (.leaf 24443218800) (.leaf 24729732720)) (.node 24801361200 (.leaf 24765546960) (.leaf 24831206400))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 22923941040 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 21261720480 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 26460754320 (.node 26093929680 (.node 25839974160 (.node 25723577880 (.leaf 25274620800) .empty) (.leaf 25891705840)) (.node 26239047120 (.leaf 26150364240) (.leaf 26390211120))) (.node 26982774000 (.node 26686492560 (.leaf 26615949360) (.leaf 26837656560)) (.node 27184997840 (.leaf 27107400320) (.leaf 27236729520))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 28400692320 (.node 28245497280 (.node 27802082880 (.node 27502778160 (.leaf 27353125800) .empty) (.leaf 27876909060)) (.node 28311156720 (.leaf 28275342480) (.leaf 28323094800))) (.node 28892143280 (.node 28657989360 (.leaf 28633484880) (.leaf 28766509200)) (.node 29137868760 (.leaf 28953574650) (.leaf 29365118640))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 27279055440 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 30577987440 (.node 30329544960 (.node 30139789680 (.node 30030240240 (.leaf 29719850160) .empty) (.leaf 30152762640)) (.node 30495825360 (.leaf 30358888560) (.leaf 30554023500))) (.node 31116605520 (.node 30797086320 (.leaf 30599288720) (.leaf 30922611720)) (.node 31426995600 (.leaf 31293971280) (.leaf 31737385680))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 32557702320 (.node 32183571420 (.node 31856766480 (.node 31820952240 (.leaf 31814983200) .empty) (.leaf 31892580720)) (.node 32485143600 (.leaf 32188862160) (.leaf 32513360880))) (.node 32857007040 (.node 32781425040 (.leaf 32707354680) (.leaf 32823750960)) (.node 33077706480 (.leaf 33030677680) (.leaf 33289336080))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 31785138000 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 29461191760 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 25199794620 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16615568970 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 34492097640 (.node 33987713760 (.node 33821433360 (.node 33784020270 (.leaf 33599726160) .empty) (.leaf 33910116240)) (.node 34168774640 (.leaf 34104110040) (.leaf 34220506320))) (.node 35294933520 (.node 34860685860 (.node 34737823120 (.leaf 34686091440) .empty) (.leaf 35085164400)) (.node 35330747760 (.leaf 35306871600) (.leaf 35366562000))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 37169212080 (.node 36461134710 (.node 36348895440 (.node 36082846800 (.leaf 35886810960) .empty) (.leaf 36444968560)) (.node 36781224480 (.leaf 36522566080) (.leaf 37014017040))) (.node 37537800300 (.node 37381584240 (.leaf 37313321760) (.leaf 37479602160)) (.node 37738260560 (.leaf 37612626480) (.leaf 38061583560))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 35384469120 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 38876357520 (.node 38614465890 (.node 38438159760 (.node 38277748080 (.leaf 38219060880) .empty) (.leaf 38580076080)) (.node 38798760000 (.leaf 38657258640) (.leaf 38840543280))) (.node 39574735200 (.node 39445406000 (.leaf 39172638960) (.leaf 39468920400)) (.node 39765201840 (.leaf 39691131480) (.leaf 39840783840))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 41403819600 (.node 40805210160 (.node 40273112880 (.node 40214914740 (.leaf 40140088560) .empty) (.leaf 40583502960)) (.node 41152551440 (.leaf 40971490560) (.leaf 41291580330))) (.node 42350338800 (.node 41669868240 (.leaf 41475874440) (.leaf 42290648400)) (.node 42386153040 (.leaf 42368245920) (.leaf 42421967280))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 40014454480 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 38177979840 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 43931281680 (.node 43260617400 (.node 43066623600 (.node 42892029180 (.leaf 42667550640) .empty) (.leaf 43115632560)) (.node 43583940400 (.leaf 43332672240) (.leaf 43765001280))) (.node 44675008560 (.node 44521577100 (.node 44463378960 (.leaf 44152988880) .empty) (.leaf 44610405840)) (.node 44895708000 (.leaf 44722037360) (.leaf 44971290000))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 46298332080 (.node 45895948560 (.node 45563852880 (.node 45267571440 (.leaf 45161756640) .empty) (.leaf 45860134320)) (.node 45937731840 (.leaf 45931762800) (.leaf 46122025950))) (.node 46636109520 (.node 46517430960 (.leaf 46458743760) (.leaf 46558512000)) (.node 46830103320 (.leaf 46736529840) (.leaf 46955628720))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 45045360360 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 48291523280 (.node 47722474800 (.node 47256889680 (.node 47198691540 (.leaf 47123865360) .empty) (.leaf 47423170080)) (.node 47955267360 (.leaf 47838871080) (.leaf 48032864880))) (.node 49119230160 (.node 48653645040 (.leaf 48387596400) (.leaf 48986205840)) (.node 49405744080 (.leaf 49352022720) (.leaf 49429620240))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 50515985520 (.node 49998668720 (.node 49875805980 (.node 49651327440 (.leaf 49507217760) .empty) (.leaf 49950632160)) (.node 50344454160 (.leaf 50050400400) (.leaf 50399589240))) (.node 50952471570 (.node 50826375600 (.leaf 50567717200) (.leaf 50915058480)) (.node 51136765680 (.leaf 51066222480) (.leaf 51362503920))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 49441558320 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 47075828800 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 42445843440 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 52178789520 (.node 51839227440 (.node 51705814160 (.node 51658785360 (.leaf 51513667920) .empty) (.leaf 51783411680)) (.node 51955066800 (.leaf 51912740880) (.leaf 52029137160))) (.node 52843911120 (.node 52478094240 (.node 52251348240 (.leaf 52223130960) .empty) (.leaf 52552920420)) (.node 52921508640 (.leaf 52915539600) (.leaf 52951353840))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 54596702160 (.node 53629586010 (.node 53442520560 (.node 53309496240 (.leaf 52999106160) .empty) (.leaf 53619886320)) (.node 54137203120 (.leaf 53813880120) (.leaf 54377603280))) (.node 109778320080 (.node 109645295760 (.leaf 54706251600) (.leaf 109669800240)) (.node 110149679640 (.leaf 109965385530) (.leaf 110376929520))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 52987168080 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 111611099600 (.node 111341355840 (.node 111042051120 (.node 110932501680 (.leaf 110731661040) .empty) (.leaf 111151600560)) (.node 111565834380 (.leaf 111370699440) (.leaf 111589798320))) (.node 112438806480 (.node 112128416400 (.leaf 111934422600) (.leaf 112305782160)) (.node 112796948880 (.leaf 112749196560) (.leaf 112826794080))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 114042488560 (.node 113569513200 (.node 113496954480 (.node 113195382300 (.leaf 112904391600) .empty) (.leaf 113525171760)) (.node 113793235920 (.leaf 113719165560) (.leaf 113835561840))) (.node 114611537040 (.node 114301146960 (.leaf 114089517360) (.leaf 114385798800)) (.node 114795831150 (.leaf 114682080240) (.leaf 114833244240))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 112832763120 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 110473002640 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 116096975280 (.node 115697902320 (.node 115403848560 (.node 115232317200 (.leaf 115180585520) .empty) (.leaf 115503908520)) (.node 115797670560 (.leaf 115749634000) (.leaf 115872496740))) (.node 116378372880 (.node 116318682480 (.leaf 116306744400) (.leaf 116342558640)) (.node 116512676280 (.leaf 116396280000) (.leaf 116629072560))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 118325132640 (.node 117715437840 (.node 117360706320 (.node 117094657680 (.leaf 116898621840) .empty) (.leaf 117456779440)) (.node 118025827920 (.leaf 117793035360) (.leaf 118181022960))) (.node 118672473920 (.node 118549611180 (.leaf 118491413040) (.leaf 118624437360)) (.node 119011772880 (.leaf 118750071440) (.leaf 119073394440))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 116762096880 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 119852354160 (.node 119626276770 (.node 119449970640 (.node 119289558960 (.leaf 119230871760) .empty) (.leaf 119591886960)) (.node 119810570880 (.leaf 119669069520) (.leaf 119816539920))) (.node 120480731280 (.node 120184449840 (.leaf 119888168400) (.leaf 120457216880)) (.node 120702942360 (.leaf 120586546080) (.leaf 120777012720))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 122303391210 (.node 121595313840 (.node 121226725620 (.node 121151899440 (.leaf 121026265360) .empty) (.leaf 121284923760)) (.node 121983301440 (.leaf 121817021040) (.leaf 122164362320))) (.node 122681679120 (.node 122487685320 (.leaf 122415630480) (.leaf 122632670160)) (.node 123362149680 (.leaf 123302459280) (.leaf 123380056800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 59 121 32125373280) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 120852594720 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 119189790720 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 114921927120 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 51447155760 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 33373987920 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 59 121 32125373280) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (59 * maximumGapScale : ℕ) 21
      (121 * (maximumGapScale / 10) : ℕ) 14200346160 =
      [0, 0, 6518191680, 6518191680, 31194203040, 31194203040, 41902660800, 41902660800, 48886437600, 48886437600, 62853991200, 62853991200, 94979364480, 94979364480, 115930694880, 115930694880, 123380056800, 133622929440, 133622929440, 136882025280, 136882025280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 59 121 14200346160 = 32125373280 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 59 121 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 59 121 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 59 121 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 59 121 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 59 121 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 59 121 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 59 121 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 59 121 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 59 121 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 59 121 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 59 121 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 59 121 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 59 121 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 59 121 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 59 121 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 59 121 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 59 121 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 59 121 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 59 121 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 59 121 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 59 121 20 phases = true := by
  decide +kernel

theorem exactSample_59_121 :
    ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((121 : ℕ) : ℝ)/10) =
      ((32125373280 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 59 121 (by decide) 32125373280 14200346160 phases ?_ phasesBound witnessGap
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
