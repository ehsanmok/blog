"""Download the two tools that conda-forge does not have in the right version, into .tools/.

Usage: python scripts/get_tools.py lean|m2

lean  the official Lean 4.37.0 release from github.com/leanprover/lean4
m2    Macaulay2 1.26.11, taken from the passagemath-macaulay2 wheel on PyPI (Linux and macOS)

Nothing is installed outside this folder. Every download is checked against a SHA-256 hash.
If M2_BINARY is set, `m2` does nothing and that program is used.
"""
import hashlib, os, platform, shutil, subprocess, sys, tarfile, urllib.request, zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TOOLS = ROOT / ".tools"
LEAN = "https://github.com/leanprover/lean4/releases/download/v4.37.0/lean-4.37.0-"
PYPI = "https://files.pythonhosted.org/packages/"
WHEEL = "/passagemath_macaulay2-10.8.17-cp312-abi3-"
URLS = {
 "lean": {
  ("linux", "x86_64"): (LEAN + "linux.tar.zst", "7b808df6098591a7f3ce1d473e7a6d55043683fc9fb35242db744ce871f25a43"),
  ("linux", "arm64"): (LEAN + "linux_aarch64.tar.zst", "fa099aaa5180a3fe5ee9765eacab0db88f4c7c510b39fe01d03095643fef0483"),
  ("darwin", "x86_64"): (LEAN + "darwin.tar.zst", "2d127193f96664b160b56e6f90e94c054e3835f068161a3c38eeb055f8802c20"),
  ("darwin", "arm64"): (LEAN + "darwin_aarch64.tar.zst", "c2873ef9f2c3432ce57ae33a5a177cc5bb3a1e7d566c154ba3af5b85f0c68676"),
  ("windows", "x86_64"): (LEAN + "windows.tar.zst", "ce49bad976f054ddb12b1e5134ec117b88f4ae40071676f6924b00d5c53a4886"),
 },
 "m2": {
  ("linux", "x86_64"): (PYPI + "a9/7d/70f0074b6e7caaa147f1df8ef9c7e26e50c1c26f11605f8226343ccd5bac" + WHEEL + "manylinux_2_28_x86_64.whl", "62828774c65c78574716d478444178f8dc88a0f06011c38938b50fcb3aa08c2d"),
  ("linux", "arm64"): (PYPI + "ec/52/9f42f3a7caf7d9f59a92489cdcfc506f9cf16ef5f61e497420faf52a4e13" + WHEEL + "manylinux_2_28_aarch64.whl", "8004d8df46aefd70d5fbc4011c020e34d8771430da832a6422c9add57c80d5d9"),
  ("darwin", "x86_64"): (PYPI + "c2/61/93301f400edf945f7c91e3dd09956f06419ebd7722217b7abda9b95d9489" + WHEEL + "macosx_13_0_x86_64.whl", "d3a296e8d2179b6baff1da0b44d5440e97d2bf6f6266d3ccdc495f3bb8381f99"),
  ("darwin", "arm64"): (PYPI + "7b/d2/41bf7cbf37f4b389dab5897bd346be86b2071a704655021e81b614d57f2c" + WHEEL + "macosx_13_0_arm64.whl", "1a1dcd2724c7f0aef21e1d58009be6b92f93cdedd7f5f2df3d75aa2cdf9b6d84"),
 },
}

def program(tool):
    exe = ".exe" if os.name == "nt" else ""
    return TOOLS / ("lean/bin/lake" + exe if tool == "lean" else "m2/sage_wheels/bin/M2")

def main(tool):
    if tool == "m2" and os.environ.get("M2_BINARY"):
        return print("using M2_BINARY =", os.environ["M2_BINARY"])
    dest, stamp = TOOLS / tool, TOOLS / f"{tool}.sha256"
    machine = {"amd64": "x86_64", "aarch64": "arm64"}.get(platform.machine().lower(), platform.machine().lower())
    key = (platform.system().lower(), machine)
    if key not in URLS[tool]:
        sys.exit(f"No {tool} download for {key}. " + (
            "Macaulay2 has no native Windows build: use WSL, or run `pixi run checks-python` for the Python checks."
            if tool == "m2" else "Install Lean 4.37.0 by hand, see https://lean-lang.org/install/"))
    url, want = URLS[tool][key]
    if stamp.exists() and stamp.read_text() == want and program(tool).exists():
        return print(tool, "is already in", dest)
    TOOLS.mkdir(exist_ok=True)
    shutil.rmtree(dest, ignore_errors=True)
    archive, sha = TOOLS / url.rsplit("/", 1)[1], hashlib.sha256()
    print("downloading", url, flush=True)
    with urllib.request.urlopen(url) as r, open(archive, "wb") as f:
        while block := r.read(1 << 20):
            sha.update(block); f.write(block)
    if sha.hexdigest() != want:
        archive.unlink()
        sys.exit(f"wrong SHA-256 for {url}")
    print("unpacking", flush=True)
    if archive.suffix == ".whl":
        with zipfile.ZipFile(archive) as z:
            z.extractall(dest)
        for p in (dest / "sage_wheels").rglob("*"):   # zip files do not keep the executable bit
            if p.is_file() and ("bin" in p.parts or "libexec" in p.parts):
                p.chmod(0o755)
    else:
        tmp = TOOLS / "unpack"
        shutil.rmtree(tmp, ignore_errors=True)
        with tarfile.open(archive, "r:zst") as t:
            t.extractall(tmp, filter="tar")
        next(tmp.iterdir()).rename(dest)
        tmp.rmdir()
    archive.unlink()
    stamp.write_text(want)
    subprocess.run([str(program(tool)), "--version"], check=True)

if __name__ == "__main__":
    if len(sys.argv) != 2 or sys.argv[1] not in URLS:
        sys.exit(__doc__)
    main(sys.argv[1])
