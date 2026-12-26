#!/usr/bin/env python3
import importlib.util
import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location("wrapper_abi_check", ROOT / "admin/wrapper-abi/check.py")
check = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check)


class PilotContract(unittest.TestCase):
    def test_matches(self):
        self.assertTrue(check.check_pilot())

    def test_range_drift_fails(self):
        family = check.runpy.run_path(str(ROOT / "admin/wrapper-abi/families/Aarch64/VgChaCha20.py"))
        ranges = dict(family["PUBLIC_RANGES"])
        ranges["vg_chacha20_apply_neon"] = (((129, 8),), (), ())
        with self.assertRaisesRegex(ValueError, "public byte ranges"):
            check.check_pilot(ranges=ranges)

    def test_observation_drift_fails(self):
        contracts = check._contract_rows()
        contracts = dict(contracts)
        kinds, outputs, _ = contracts["vg_chacha20_apply_sve2"]
        contracts["vg_chacha20_apply_sve2"] = (kinds, outputs, [(0, 128, 7)])
        with self.assertRaisesRegex(ValueError, "public byte ranges"):
            check.check_pilot(contracts=contracts)

    def test_output_drift_fails(self):
        outputs = check.runpy.run_path(str(ROOT / "admin/wrapper-abi/families/Aarch64/VgChaCha20.py"))["OUTPUT_LENGTHS"]
        outputs = dict(outputs)
        outputs["vg_chacha20_init"] = ((0, 769),)
        with self.assertRaisesRegex(ValueError, "output lengths"):
            check.check_pilot(outputs=outputs)


if __name__ == "__main__":
    unittest.main()
