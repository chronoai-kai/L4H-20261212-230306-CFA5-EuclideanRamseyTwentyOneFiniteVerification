import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 258658400 (.node 99768240 (.node 66512160 (.leaf 58198140) (.leaf 77597520)) (.node 148140720 (.leaf 116396280) (.leaf 232792560))) (.node 432329040 (.node 387987600 (.leaf 275118480) (.leaf 402096240)) (.node 498841200 (.leaf 494684190) (.leaf 529074000))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 931170240 (.node 814773960 (.node 656051760 (.leaf 594914320) (.leaf 698377680)) (.node 872972100 (.leaf 864658080) (.leaf 897914160))) (.node 1056520080 (.node 1008767760 (.leaf 984891600) (.leaf 1020705840)) (.node 1163962800 (.leaf 1086365280) (.leaf 1215694480))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 543182640 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 1758877120 (.node 1474352880 (.node 1296987120 (.leaf 1251260010) (.leaf 1422621200)) (.node 1662804000 (.leaf 1629547920) (.leaf 1687746060))) (.node 1862340480 (.node 1821259440 (.leaf 1766484720) (.leaf 1836474640)) (.node 1901139240 (.leaf 1876034160) (.leaf 1930808880))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 2222110800 (.node 2095133040 (.node 2028620880 (.leaf 1978736760) (.leaf 2066033970)) (.node 2166761520 (.leaf 2130947280) (.leaf 2172730560))) (.node 2405523120 (.node 2327925600 (.leaf 2250328080) (.leaf 2349088560)) (.node 2444321880 (.leaf 2427693840) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 1939938000 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1230474960 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 2826766800 (.node 2560718160 (.node 2502520020 (.leaf 2476066320) (.leaf 2508986480)) (.node 2715913200 (.leaf 2603044080) (.leaf 2793510720))) (.node 3026303280 (.node 2922839920 (.leaf 2893278960) (.leaf 2987504520)) (.node 3200897700 (.leaf 3181498320) (.leaf 3225839760))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 3624912720 (.node 3336693360 (.node 3277002960 (.leaf 3259095840) (.leaf 3312817200)) (.node 3530687160 (.leaf 3491888400) (.leaf 3595351760))) (.node 3724680960 (.node 3672949280 (.leaf 3637383750) (.leaf 3691424880)) (.node 3957473520 (.leaf 3802278480) (.leaf 4009205200))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 3241188720 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 4345461120 (.node 4169103120 (.node 4057241760 (.leaf 4023985680) (.leaf 4073869800)) (.node 4216131920 (.leaf 4190266080) (.leaf 4296080880))) (.node 4458872880 (.node 4387244400 (.leaf 4368283920) (.leaf 4423058640)) (.node 4500656160 (.leaf 4477833360) (.leaf 4532608080))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 5043838800 (.node 4822131600 (.node 4677014160 (.leaf 4655851200) (.leaf 4772247480)) (.node 4836912080 (.leaf 4830445620) (.leaf 4888643760))) (.node 5221204560 (.node 5173168000 (.leaf 5121436320) (.leaf 5208733530)) (.node 5354228880 (.leaf 5315430120) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 4550036400 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 4015671660 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 2460949920 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 5923277360 (.node 5620277520 (.node 5569114320 (.leaf 5533300080) (.leaf 5587021440)) (.node 5819814000 (.leaf 5645219580) (.leaf 5858612760))) (.node 6023507490 (.node 5975009040 (.leaf 5952838320) (.leaf 6019350480)) (.node 6116095440 (.leaf 6052606560) (.leaf 6130204080))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 6497028720 (.node 6385167360 (.node 6337130800 (.leaf 6285399120) (.leaf 6370050960)) (.node 6418423440 (.leaf 6401795400) (.leaf 6440594160))) (.node 6643541520 (.node 6595789200 (.leaf 6518191680) (.leaf 6624006480)) (.node 6679355760 (.leaf 6673386720) (.leaf 6715170000))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 6243073200 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 7079632560 (.node 6944978040 (.node 6817496400 (.leaf 6780083310) (.leaf 6906179280)) (.node 7009642640 (.leaf 6970083120) (.leaf 7024857840))) (.node 7216569360 (.node 7158371220 (.leaf 7134407280) (.leaf 7183313280)) (.node 7423496080 (.leaf 7371764400) (.leaf 7488160680))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 7837349520 (.node 7682154480 (.node 7615642320 (.leaf 7594857270) (.leaf 7630422800)) (.node 7789597200 (.leaf 7759752000) (.leaf 7825411440))) (.node 7981459200 (.node 7914947040 (.leaf 7861225680) (.leaf 7973145180)) (.node 8147739600 (.leaf 8031343320) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 7549130160 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 6750984240 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 8509861360 (.node 8347276080 (.node 8302934640 (.leaf 8251202960) (.leaf 8317043280)) (.node 8444021040 (.leaf 8413788240) (.leaf 8458129680))) (.node 8697976560 (.node 8587458880 (.leaf 8570998800) (.leaf 8613324720)) (.node 8746349040 (.leaf 8729721000) (.leaf 8779605120))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 9145422000 (.node 8971467120 (.node 8923714800 (.leaf 8846117280) (.leaf 8935652880)) (.node 9078909840 (.leaf 9001312320) (.leaf 9130641520))) (.node 9337568240 (.node 9211934160 (.leaf 9166207050) (.leaf 9272903640)) (.node 9544494960 (.leaf 9389299920) (.leaf 9571882320))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 8787919140 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 9943567920 (.node 9736206480 (.node 9626657040 (.leaf 9602693100) (.leaf 9681431760)) (.node 9816086280 (.leaf 9751421680) (.leaf 9854885040))) (.node 10087677600 (.node 10045894320 (.leaf 10010080080) (.leaf 10081708560)) (.node 10137057840 (.leaf 10117522800) (.leaf 10165275120))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 10475665200 (.node 10359268920 (.node 10320470160 (.leaf 10301070780) (.leaf 10342640880)) (.node 10391013360 (.leaf 10375896960) (.leaf 10423933520))) (.node 10708457760 (.node 10630860240 (.leaf 10517991120) (.leaf 10644968880)) (.node 10741713840 (.leaf 10737556830) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 10264035600 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 9577751040 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 8190065520 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 5509423920 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 11174042880 (.node 10941250320 (.node 10837786960 (.leaf 10824854040) (.leaf 10902451560)) (.node 11115844740 (.leaf 11044713680) (.leaf 11140786800))) (.node 11263578480 (.node 11227764240 (.leaf 11191950000) (.leaf 11251640400)) (.node 11539859760 (.leaf 11406835440) (.leaf 11552330790))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 11938932720 (.node 11872420560 (.node 11665493840 (.leaf 11639628000) (.leaf 11717225520)) (.node 11924152240 (.leaf 11905676640) (.leaf 11930618700))) (.node 12211027920 (.node 12105213120 (.leaf 11988816840) (.leaf 12173681520)) (.node 12271493520 (.leaf 12228456240) (.leaf 12283230960))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 11587896320 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 12687194520 (.node 12464983440 (.node 12373819920 (.leaf 12338005680) (.leaf 12415603200)) (.node 12570798240 (.leaf 12544932400) (.leaf 12591961200))) (.node 12745392660 (.node 12718938960 (.leaf 12703822560) (.leaf 12737078640)) (.node 12803590800 (.leaf 12751859120) (.leaf 12958785840))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 13448247120 (.node 13165712560 (.node 13123680570 (.leaf 13069639440) (.leaf 13136151600)) (.node 13269175920 (.leaf 13230377160) (.leaf 13424370960))) (.node 13535224560 (.node 13501968480 (.leaf 13484061360) (.leaf 13519875600)) (.node 13579566000 (.leaf 13560166620) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 13036383360 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 12308906610 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 14200346160 (.node 13934297520 (.node 13838224400 (.leaf 13773559800) (.leaf 13867785360)) (.node 14045151120 (.leaf 13967553600) (.leaf 14158020240))) (.node 14300114400 (.node 14258544300 (.leaf 14252077840) (.leaf 14284998000)) (.node 14411975760 (.leaf 14316742440) (.leaf 14433138720))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 14821126320 (.node 14665931280 (.node 14594302800 (.leaf 14588333760) (.leaf 14630117040)) (.node 14732443440 (.leaf 14695030350) (.leaf 14775480720))) (.node 14898723840 (.node 14859925080 (.leaf 14830255440) (.leaf 14885030160)) (.node 15002187200 (.leaf 14939804880) (.leaf 15065004240))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 14538953520 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 15530589360 (.node 15286711440 (.node 15131516400 (.leaf 15098260320) (.leaf 15247912680)) (.node 15364308960 (.leaf 15338443120) (.leaf 15464077200))) (.node 15752296560 (.node 15674699040 (.leaf 15597101520) (.leaf 15740358480)) (.node 15829894080 (.leaf 15776172720) (.leaf 15863150160))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 16262223120 (.node 16062686640 (.node 15946290360 (.leaf 15896406240) (.leaf 15959223280)) (.node 16217881680 (.leaf 16166150000) (.leaf 16231990320))) (.node 16373076720 (.node 16328735280 (.leaf 16266380130) (.leaf 16358968080)) (.node 16502405920 (.leaf 16485945840) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 15888092220 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 15073318260 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 13734761040 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 16739901360 (.node 16661296080 (.node 16612923600 (.leaf 16580003440) (.leaf 16644668040)) (.node 16694552160 (.leaf 16683466800) (.leaf 16702866180))) (.node 16916259360 (.node 16850599920 (.leaf 16838661840) (.leaf 16886414160)) (.node 16993856880 (.leaf 16922228400) (.leaf 17060369040))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 35008419600 (.node 17377279920 (.node 17187850680 (.leaf 17149051920) (.leaf 17252515280)) (.node 17459442000 (.leaf 17432054640) (.leaf 34996481520))) (.node 35151676560 (.node 35074079040 (.leaf 35044233840) (.leaf 35080048080)) (.node 35238973770 (.leaf 35218188720) (.leaf 35284700880))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 17081154090 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 35699423760 (.node 35617261680 (.node 35462066640 (.leaf 35410334960) (.leaf 35589874320)) (.node 35650517760 (.leaf 35644649040) (.leaf 35675459820))) (.node 35927651760 (.node 35824188400 (.leaf 35754198480) (.leaf 35888853000)) (.node 36082846800 (.leaf 36016334640) (.leaf 36154475280))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 36463780080 (.node 36373837500 (.node 36238041840 (.leaf 36190289520) (.leaf 36336802320)) (.node 36415407600 (.leaf 36393236880) (.leaf 36432035640))) (.node 36703626960 (.node 36548431920 (.leaf 36496700240) (.leaf 36590757840)) (.node 36810323550 (.leaf 36717735600) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 36160444320 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 35345670360 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 37188611460 (.node 36975218280 (.node 36858822000 (.leaf 36844713360) (.leaf 36910553680)) (.node 37117480400 (.leaf 37014017040) (.leaf 37180297440))) (.node 37300530960 (.node 37246809600 (.leaf 37213553520) (.leaf 37264716720)) (.node 37336345200 (.leaf 37324407120) (.leaf 37363205880))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 37996918960 (.node 37738260560 (.node 37612626480 (.leaf 37546114320) (.leaf 37712394720)) (.node 37945187280 (.leaf 37789992240) (.leaf 37978443360))) (.node 38074516480 (.node 38011699440 (.leaf 38003385420) (.leaf 38061583560)) (.node 38191673520 (.leaf 38177979840) (.leaf 38246448240))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 37479602160 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 38488369920 (.node 38381673330 (.node 38344260240 (.leaf 38301222960) (.leaf 38355997680)) (.node 38446586640 (.leaf 38410772400) (.leaf 38482400880))) (.node 38664727920 (.node 38617699120 (.leaf 38537750160) (.leaf 38643564960)) (.node 38776589280 (.leaf 38759961240) (.leaf 38791705680))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 39208918320 (.node 39031552560 (.node 38824625840 (.leaf 38818159380) (.leaf 38876357520)) (.node 39142406160 (.leaf 39109150080) (.leaf 39196447290))) (.node 39497137680 (.node 39303143880 (.leaf 39238479280) (.leaf 39341942640)) (.node 39574735200 (.leaf 39556828080) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 19 39 10398067680) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 38809845360 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 38283794640 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 36814480560 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 16528271760 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 10786055280 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 19 39 10398067680) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (19 * maximumGapScale : ℕ) 21
      (39 * (maximumGapScale / 10) : ℕ) 2172730560 =
      [0, 232792560, 3491888400, 3569485920, 3569485920, 13967553600, 20796135360, 22968865920, 26460754320, 27003936960, 27547119600, 27547119600, 29487057600, 29719850160, 32978946000, 37324407120, 37712394720, 40350710400, 41204283120, 42756233520, 43454611200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 19 39 2172730560 = 10398067680 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 19 39 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 19 39 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 19 39 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 19 39 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 19 39 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 19 39 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 19 39 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 19 39 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 19 39 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 19 39 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 19 39 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 19 39 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 19 39 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 19 39 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 19 39 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 19 39 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 19 39 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 19 39 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 19 39 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 19 39 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 19 39 20 phases = true := by
  decide +kernel

theorem exactSample_19_39 :
    ramseyMaxGap ((19 : ℕ) : ℝ) 21 (((39 : ℕ) : ℝ)/10) =
      ((10398067680 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 19 39 (by decide) 10398067680 2172730560 phases ?_ phasesBound witnessGap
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
