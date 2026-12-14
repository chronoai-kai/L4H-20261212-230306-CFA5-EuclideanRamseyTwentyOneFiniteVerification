import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 698377680 (.node 407386980 (.node 232792560 (.leaf 148140720) (.leaf 387987600)) (.node 646646000 (.leaf 465585120) (.leaf 662563440))) (.node 1109188080 (.node 931170240 (.leaf 814773960) (.leaf 1008767760)) (.node 1309458150 (.leaf 1163962800) (.leaf 1319157840))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2059318800 (.node 1804142340 (.node 1544896080 (.leaf 1370889520) (.leaf 1629547920)) (.node 1968155280 (.leaf 1862340480) (.leaf 2043401360))) (.node 2405523120 (.node 2211529320 (.leaf 2095133040) (.leaf 2327925600)) (.node 2505943440 (.leaf 2487204720) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1343034000 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3108465360 (.node 2741779040 (.node 2715913200 (.leaf 2706213510) (.leaf 2739789360)) (.node 2941651440 (.leaf 2767644880) (.leaf 3026303280))) (.node 3440156720 (.node 3364910640 (.leaf 3200897700) (.leaf 3414290880)) (.node 3491888400 (.leaf 3456074160) (.leaf 3608284680))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4267863600 (.node 4102968870 (.node 3883960080 (.leaf 3802278480) (.leaf 3957473520)) (.node 4136544720 (.leaf 4112668560) (.leaf 4138534400))) (.node 4597653060 (.node 4423058640 (.leaf 4338406800) (.leaf 4505220720)) (.node 4811046240 (.leaf 4761666000) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3724680960 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2560718160 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5535289760 (.node 5199033840 (.node 5005040040 (.leaf 4888643760) (.leaf 5121436320)) (.node 5509423920 (.leaf 5354228880) (.leaf 5533300080))) (.node 5901976080 (.node 5735162160 (.leaf 5664618960) (.leaf 5819814000)) (.node 6207801600 (.leaf 6158421360) (.leaf 6213770640))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 6930055440 (.node 6595789200 (.node 6401795400 (.leaf 6285399120) (.leaf 6518191680)) (.node 6775488720 (.leaf 6750984240) (.leaf 6906179280))) (.node 7268301040 (.node 7131917520 (.leaf 7061374320) (.leaf 7216569360)) (.node 7555176720 (.leaf 7298731440) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6233667440 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 8147739600 (.node 7798550760 (.node 7630422800 (.leaf 7610526000) (.leaf 7682154480)) (.node 7914947040 (.leaf 7901253360) (.leaf 7992544560))) (.node 8326810800 (.node 8205937740 (.leaf 8172244080) (.leaf 8302934640)) (.node 8613324720 (.leaf 8458129680) (.leaf 8665056400))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 9311702400 (.node 9027178160 (.node 9001312320 (.leaf 8951932080) (.leaf 9007281360)) (.node 9195306120 (.leaf 9078909840) (.leaf 9298008720))) (.node 9602693100 (.node 9389299920 (.leaf 9375191280) (.leaf 9544494960)) (.node 9723566160 (.leaf 9699690000) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 8700621930 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 7604556960 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4836912080 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 10475665200 (.node 10348687440 (.node 10061811760 (.leaf 10010080080) (.leaf 10097377290)) (.node 10404036720 (.leaf 10398067680) (.leaf 10423933520))) (.node 10771946640 (.node 10694764080 (.leaf 10592061480) (.leaf 10708457760)) (.node 10999448460 (.leaf 10941250320) (.leaf 11063772720))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 11820688880 (.node 11639628000 (.node 11406835440 (.leaf 11251640400) (.leaf 11494132650)) (.node 11794823040 (.leaf 11745442800) (.leaf 11800792080))) (.node 12105213120 (.node 11988816840 (.leaf 11872420560) (.leaf 12091519440)) (.node 12338005680 (.leaf 12168702000) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 11096445360 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 13142198160 (.node 12694041360 (.node 12481262640 (.leaf 12460528080) (.leaf 12493200720)) (.node 12890888010 (.leaf 12803590800) (.leaf 13036383360))) (.node 13385572200 (.node 13197547440 (.leaf 13191578400) (.leaf 13269175920)) (.node 13565457360 (.leaf 13501968480) (.leaf 13734761040))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 14538953520 (.node 14200346160 (.node 13889956080 (.leaf 13878018000) (.leaf 14090796720)) (.node 14394339960 (.leaf 14287643370) (.leaf 14433138720))) (.node 14594302800 (.node 14562467920 (.leaf 14549535000) (.leaf 14588333760)) (.node 14782327560 (.leaf 14665931280) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 13792959180 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 12396203820 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 15791095320 (.node 15286711440 (.node 15189714540 (.leaf 15131516400) (.leaf 15274773360)) (.node 15487552080 (.leaf 15352056720) (.leaf 15597101520))) (.node 15991058160 (.node 15959223280 (.leaf 15829894080) (.leaf 15985089120)) (.node 16179082920 (.leaf 16062686640) (.leaf 16321345040))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 16884307440 (.node 16683466800 (.node 16586469900 (.leaf 16528271760) (.leaf 16671528720)) (.node 16761064320 (.leaf 16748812080) (.leaf 16782227280))) (.node 17355978640 (.node 17187850680 (.leaf 16993856880) (.leaf 17226649440)) (.node 17459442000 (.leaf 17381844480) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 16358968080 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 18157819680 (.node 17925027120 (.node 17718100400 (.leaf 17575838280) (.leaf 17755723440)) (.node 18068284080 (.leaf 17983225260) (.leaf 18080222160))) (.node 18623404800 (.node 18390612240 (.leaf 18178982640) (.leaf 18584606040)) (.node 18752734000 (.leaf 18748754640) (.leaf 18778599840))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 19476977520 (.node 19152478800 (.node 18885296430 (.leaf 18883584720) (.leaf 19114855760)) (.node 19379980620 (.leaf 19321782480) (.leaf 19465039440))) (.node 19787367600 (.node 19575738000 (.leaf 19554575040) (.leaf 19640340720)) (.node 20020160160 (.leaf 19981361400) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 18856197360 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 17486829360 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 14962212720 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 9854885040 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 20718537840 (.node 20280340080 (.node 20175355200 (.leaf 20149489360) (.leaf 20252952720)) (.node 20549234160 (.leaf 20282051790) (.leaf 20563342800))) (.node 20873732880 (.node 20847867040 (.leaf 20776735980) (.leaf 20861794800)) (.node 20972493360 (.leaf 20951330400) (.leaf 21037096080))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 21678807150 (.node 21546244720 (.node 21416915520 (.leaf 21378116760) (.leaf 21542265360)) (.node 21649708080 (.leaf 21572110560) (.leaf 21677095440))) (.node 22173491340 (.node 21960098160 (.leaf 21945989520) (.leaf 22115293200)) (.node 22258550160 (.leaf 22244622400) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 21184122960 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 22939020720 (.node 22580878320 (.node 22348085760 (.leaf 22279617360) (.leaf 22369248720)) (.node 22774872120 (.leaf 22697274600) (.leaf 22813670880))) (.node 23075562510 (.node 22968865920 (.leaf 22943000080) (.leaf 23046463440)) (.node 23512048560 (.leaf 23356853520) (.leaf 23570246700))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 24171627480 (.node 23744841120 (.node 23667243600 (.leaf 23641377760) (.leaf 23676372720)) (.node 23928624720 (.leaf 23766004080) (.leaf 23977633680))) (.node 24339755440 (.node 24210426240 (.leaf 24189263280) (.leaf 24335776080)) (.node 24472317870 (.leaf 24443218800) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 23615511920 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 22270488240 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 25162759440 (.node 25016246640 (.node 24967002060 (.leaf 24908803920) (.leaf 25012267280)) (.node 25073128080 (.leaf 25063998960) (.leaf 25141596480))) (.node 25586018640 (.node 25374389040 (.leaf 25325380080) (.leaf 25568382840)) (.node 25732531440 (.leaf 25607181600) (.leaf 25736510800))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 26771144400 (.node 26409022640 (.node 26150364240 (.leaf 25995169200) (.leaf 26305559280)) (.node 26469883440 (.leaf 26413002000) (.leaf 26559514800))) (.node 53775081360 (.node 53596010160 (.leaf 53568154640) (.leaf 53629586010)) (.node 53829856080 (.leaf 53817407280) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 25839974160 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 54531657180 (.node 54240666480 (.node 54007873920 (.leaf 53946612720) (.leaf 54124270200)) (.node 54292398160 (.leaf 54276480720) (.leaf 54473459040))) (.node 54939044160 (.node 54706251600 (.leaf 54551056560) (.leaf 54790903440)) (.node 55026341370 (.leaf 54964910000) (.leaf 55133037960))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 55637421840 (.node 55327031760 (.node 55226611440 (.leaf 55214162640) (.leaf 55288233000)) (.node 55404629280 (.leaf 55343368080) (.leaf 55521025560))) (.node 55870214400 (.node 55689153520 (.leaf 55673236080) (.leaf 55829133360)) (.node 55947811920 (.leaf 55928412540) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 55171836720 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 53930276400 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 24753608880 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 56723787120 (.node 56361665360 (.node 56335799520 (.leaf 56187658800) (.leaf 56353706640)) (.node 56568592080 (.leaf 56529793320) (.leaf 56610918000))) (.node 57060043040 (.node 56917780920 (.leaf 56801384640) (.leaf 57034177200)) (.node 57085908880 (.leaf 57069991440) (.leaf 57225888720))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 57926548680 (.node 57584414160 (.node 57344567280 (.leaf 57325167900) (.leaf 57499762320)) (.node 57750462000 (.leaf 57732554880) (.leaf 57758420720))) (.node 58198140000 (.node 58007673360 (.leaf 57965347440) (.leaf 58120542480)) (.node 58314536280 (.leaf 58234896720) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 57266969760 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 58896517680 (.node 58622644080 (.node 58466746800 (.leaf 58456798400) (.leaf 58586127600)) (.node 58721923260 (.leaf 58663725120) (.leaf 58741322640))) (.node 59155176080 (.node 59129310240 (.leaf 58981169520) (.leaf 59147217360)) (.node 59362102800 (.leaf 59323304040) (.leaf 59404428720))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 60060480480 (.node 59853553760 (.node 59631652080 (.leaf 59623994430) (.leaf 59827687920)) (.node 59982882960 (.leaf 59863502160) (.leaf 60019399440))) (.node 60526065600 (.node 60138078000 (.leaf 60118678620) (.leaf 60293273040)) (.node 60551931440 (.leaf 60543972720) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 59517297840 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 58430932560 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 61515433980 (.node 60914053200 (.node 60758858160 (.leaf 60720059400) (.leaf 60801184080)) (.node 61224443280 (.leaf 61020749790) (.leaf 61379638320))) (.node 61940728080 (.node 61690028400 (.leaf 61586565040) (.leaf 61922820960)) (.node 62018676720 (.leaf 61948686800) (.leaf 62116814760))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 62983320400 (.node 62523180720 (.node 62310808560 (.leaf 62197939440) (.leaf 62417505150)) (.node 62776393680 (.leaf 62621198640) (.leaf 62912189340))) (.node 63345442160 (.node 63319576320 (.leaf 63086783760) (.leaf 63337483440)) (.node 63435972600 (.leaf 63415432080) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 62155613520 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 64308944700 (.node 63814260510 (.node 63594694800 (.leaf 63552368880) (.leaf 63707563920)) (.node 64017954000 (.leaf 63919936080) (.leaf 64173149040))) (.node 64734238800 (.node 64483539120 (.leaf 64380075760) (.leaf 64716331680)) (.node 64812187440 (.leaf 64742197520) (.leaf 64910325480))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 66130994160 (.node 65569904400 (.node 65211015870 (.leaf 64991450160) (.leaf 65414709360)) (.node 65880294480 (.leaf 65705700060) (.leaf 66113087040))) (.node 66388205520 (.node 66307080840 (.leaf 66138952880) (.leaf 66345879600)) (.node 67509842400 (.leaf 66811464720) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 35 3 16295479200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 64949124240 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 63513570120 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 60621921360 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 56103006960 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 20145510000 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 35 3 16295479200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (35 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 21184122960 =
      [0, 8380532160, 8380532160, 10708457760, 11639628000, 13967553600, 13967553600, 30263032800, 30263032800, 36315639360, 39574735200, 44230586400, 44230586400, 52611118560, 52611118560, 55404629280, 59594895360, 61922820960, 67044257280, 78683885280, 78683885280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 35 3 21184122960 = 16295479200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 35 3 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 35 3 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 35 3 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 35 3 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 35 3 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 35 3 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 35 3 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 35 3 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 35 3 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 35 3 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 35 3 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 35 3 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 35 3 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 35 3 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 35 3 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 35 3 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 35 3 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 35 3 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 35 3 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 35 3 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 35 3 20 phases = true := by
  decide +kernel

theorem exactSample_35_3 :
    ramseyMaxGap ((35 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((16295479200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 35 3 (by decide) 16295479200 21184122960 phases ?_ phasesBound witnessGap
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
